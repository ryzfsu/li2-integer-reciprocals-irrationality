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
def q11EdgeS000G020082F01U : Rat := ((19533668778079534195949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082F01LogArgument : Rat := ((381596632730974222852493456448969253928010601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082F01AtanArgument : Rat := ((19533668778079534195949 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082F01U_exact : q11EdgeS000G020082X + frequencyEdge 1 = q11EdgeS000G020082F01U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 2 + (3 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (19533668778079534195949 : Int) * 5001236315068554005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G020082X + frequencyEdge 1) = N3.frac (19533668778079534195949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082F01U = N3.frac (19533668778079534195949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19533668778079534195949 : Int) * 5001236315068554005000 = (19533668778079534195949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X + frequencyEdge 1) = q11EdgeS000G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082F01LogArgument_exact : q11EdgeS000G020082F01U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082F01LogArgument := by
  have hBridge1 : q11EdgeS000G020082F01U = N3.frac (19533668778079534195949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19533668778079534195949 : Int) * (19533668778079534195949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (381564215931719202564390956448969253928010601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082F01U * q11EdgeS000G020082F01U) = N3.frac (381564215931719202564390956448969253928010601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01U ^ 2) = (q11EdgeS000G020082F01U * q11EdgeS000G020082F01U) := pow_two q11EdgeS000G020082F01U
  have hBridge8 : (q11EdgeS000G020082F01U ^ 2) = N3.frac (381564215931719202564390956448969253928010601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381564215931719202564390956448969253928010601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082F01U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082F01LogArgument = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 = (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082F01U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082F01AtanArgument_exact : q11EdgeS000G020082F01U / q11EdgeS000G020082Y = q11EdgeS000G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G020082F01U = N3.frac (19533668778079534195949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19533668778079534195949 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (19533668778079534195949 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082F01U / q11EdgeS000G020082Y) = N3.frac (19533668778079534195949) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082F01AtanArgument = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19533668778079534195949 : Int) * 180046658550000000000 = (19533668778079534195949 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082F01U / q11EdgeS000G020082Y) = q11EdgeS000G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082F01LogK : Int := 4
def q11EdgeS000G020082F01LogDown : Rat := ((524203154357 : Rat) / 549755813888)
def q11EdgeS000G020082F01LogUp : Rat := ((1048406308715 : Rat) / 1099511627776)
def q11EdgeS000G020082F01LogY : Rat := ((-25552659531 : Rat) / 1073958968245)
theorem q11EdgeS000G020082F01LogK_exact : logRed q11EdgeS000G020082F01LogArgument = q11EdgeS000G020082F01LogK := by
  have hBridge1 : q11EdgeS000G020082F01LogArgument = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12471807213246587898917879611568808243349401 : Int) * 381596632730974222852493456448969253928010601 + (-190273878447405971857703302069837311316143395 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082F01LogArgument.num = (381596632730974222852493456448969253928010601 : Int) ∧ q11EdgeS000G020082F01LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (12471807213246587898917879611568808243349401) (-190273878447405971857703302069837311316143395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381596632730974222852493456448969253928010601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381596632730974222852493456448969253928010601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381596632730974222852493456448969253928010601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400197834866567820539105324825624640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381596632730974222852493456448969253928010601 : Int) * 1 * (400197834866567820539105324825624640400000000 : Int) = (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082F01LogArgument / pow2z (4 : Int)) = N3.frac (381596632730974222852493456448969253928010601) (400197834866567820539105324825624640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400197834866567820539105324825624640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400197834866567820539105324825624640399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381596632730974222852493456448969253928010601 : Int) * 3 ≤ (4 : Int) * 400197834866567820539105324825624640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456001441273348613598940929955590799815968197 rfl
  have hBridge42 : (q11EdgeS000G020082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400197834866567820539105324825624640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400197834866567820539105324825624640399999999 rfl
  have hInt45 : (2 : Int) * 400197834866567820539105324825624640400000000 ≤ (381596632730974222852493456448969253928010601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344394228459787027479269719695658480984031803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381596632730974222852493456448969253928010601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G020082F01LogDown_exact : rdn (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK) = q11EdgeS000G020082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogArgument = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400197834866567820539105324825624640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381596632730974222852493456448969253928010601 : Int) * 1 * (400197834866567820539105324825624640400000000 : Int) = (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK) = N3.frac (381596632730974222852493456448969253928010601) (400197834866567820539105324825624640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400197834866567820539105324825624640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048406308714 : Int) * 400197834866567820539105324825624640400000000 ≤ (381596632730974222852493456448969253928010601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80612605102251152099674102675581381294053376 rfl
  have hInt18 : (381596632730974222852493456448969253928010601 : Int) * 1099511627776 < ((1048406308714 : Int)+1) * 400197834866567820539105324825624640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319585229764316668439431222150043259105946623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK)) = N3.frac (1048406308714) 1099511627776 := root129_rdn_cert (1048406308714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F01LogDown = N3.frac (524203154357) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048406308714 : Int) * 549755813888 = (524203154357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK)) = q11EdgeS000G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F01LogUp_exact : rup (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK) = q11EdgeS000G020082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogArgument = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400197834866567820539105324825624640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381596632730974222852493456448969253928010601 : Int) * 1 * (400197834866567820539105324825624640400000000 : Int) = (381596632730974222852493456448969253928010601 : Int) * 25012364679160488783694082801601540025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK) = N3.frac (381596632730974222852493456448969253928010601) (400197834866567820539105324825624640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400197834866567820539105324825624640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048406308715 : Int)-1) * 400197834866567820539105324825624640400000000 < (381596632730974222852493456448969253928010601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80612605102251152099674102675581381294053375 rfl
  have hInt18 : (381596632730974222852493456448969253928010601 : Int) * 1099511627776 ≤ (1048406308715 : Int) * 400197834866567820539105324825624640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319585229764316668439431222150043259105946624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK)) = N3.frac (1048406308715) 1099511627776 := root129_rup_cert (1048406308715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F01LogUp = N3.frac (1048406308715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048406308715 : Int) * 1099511627776 = (1048406308715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082F01LogArgument / pow2z q11EdgeS000G020082F01LogK)) = q11EdgeS000G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F01LogY_exact : logCoordinate q11EdgeS000G020082F01LogDown = q11EdgeS000G020082F01LogY := by
  have hBridge1 : q11EdgeS000G020082F01LogDown = N3.frac (524203154357) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524203154357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25552659531 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082F01LogDown - (1 : Rat)) = N3.frac (-25552659531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524203154357 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073958968245 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082F01LogDown + (1 : Rat)) = N3.frac (1073958968245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25552659531 : Int) * 549755813888 * (1073958968245 : Int) = (-25552659531 : Int) * 549755813888 * (1073958968245 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082F01LogDown - (1 : Rat)) / (q11EdgeS000G020082F01LogDown + (1 : Rat))) = N3.frac (-25552659531) (1073958968245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082F01LogDown = ((q11EdgeS000G020082F01LogDown - (1 : Rat)) / (q11EdgeS000G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082F01LogDown = N3.frac (-25552659531) (1073958968245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt23 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25552659531 : Int) * 1073958968245 = (-25552659531 : Int) * 1073958968245 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082F01LogDown = q11EdgeS000G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082F01LogH0 : Rat := ((22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276 : Rat) / 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875)
def q11EdgeS000G020082F01LogH1 : Rat := ((19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123 : Rat) / 58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625)
def q11EdgeS000G020082F01LogH2 : Rat := ((3376948738587530179778903570797437998189215546384503026722217149620794656 : Rat) / 16877915922826770874903483241621326657683580445125554513566661071587671875)
def q11EdgeS000G020082F01LogH3 : Rat := ((14639785348670724852618089846634252983894080275847 : Rat) / 102433374753121590504635582170170947140414563048125)
def q11EdgeS000G020082F01LogH4 : Rat := ((12693142965894478948439924 : Rat) / 114185398681912626919622475)
def q11EdgeS000G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F01LogP1 : Rat := ((652938409107205139961 : Rat) / 1153387865473864918380025)
def q11EdgeS000G020082F01LogP2 : Rat := ((426328566087447988057008266132057599081521 : Rat) / 1330303568222358318242020547664557755070319000625)
def q11EdgeS000G020082F01LogP3 : Rat := ((278366295698094257788971278313073700258269354058537083853760681 : Rat) / 1534355992984251897718498476511029696153052767738686773960605551962515625)
def q11EdgeS000G020082F01LogP4 : Rat := ((181756046262179506703506071315671626040139431144734824348456619180347736062803673441 : Rat) / 1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625)
def q11EdgeS000G020082F01LogP5 : Rat := ((118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801 : Rat) / 2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625)
def q11EdgeS000G020082F01LogP6 : Rat := ((77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761 : Rat) / 2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625)
theorem q11EdgeS000G020082F01LogH6_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 6 0 = q11EdgeS000G020082F01LogH6 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082F01LogH5_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 5 1 = q11EdgeS000G020082F01LogH5 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153387865473864918380025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH6)) = q11EdgeS000G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 5 0 q11EdgeS000G020082F01LogH6 q11EdgeS000G020082F01LogH5 q11EdgeS000G020082F01LogH6_exact hBridge32
theorem q11EdgeS000G020082F01LogH4_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 4 2 = q11EdgeS000G020082F01LogH4 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH4 = N3.frac (12693142965894478948439924) (114185398681912626919622475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12687266520212514102180275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (1 : Int) * (12687266520212514102180275 : Int) = (652938409107205139961 : Int) * 1153387865473864918380025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH5) = N3.frac (652938409107205139961) (12687266520212514102180275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12687266520212514102180275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114185398681912626919622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12687266520212514102180275 + (652938409107205139961 : Int) * 9) * (114185398681912626919622475 : Int) = (12693142965894478948439924 : Int) * 9 * 12687266520212514102180275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH5)) = N3.frac (12693142965894478948439924) (114185398681912626919622475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114185398681912626919622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114185398681912626919622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12693142965894478948439924 : Int) * 114185398681912626919622475 = (12693142965894478948439924 : Int) * 114185398681912626919622475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH5)) = q11EdgeS000G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 4 1 q11EdgeS000G020082F01LogH5 q11EdgeS000G020082F01LogH4 q11EdgeS000G020082F01LogH5_exact hBridge32
theorem q11EdgeS000G020082F01LogH3_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 3 3 = q11EdgeS000G020082F01LogH3 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH3 = N3.frac (14639785348670724852618089846634252983894080275847) (102433374753121590504635582170170947140414563048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH4 = N3.frac (12693142965894478948439924) (114185398681912626919622475) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114185398681912626919622475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14633339250445941500662226024310135305773509006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (12693142965894478948439924 : Int) * (14633339250445941500662226024310135305773509006875 : Int) = (920871174969050279409117474873954017224466996 : Int) * 1153387865473864918380025 * 114185398681912626919622475 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH4) = N3.frac (920871174969050279409117474873954017224466996) (14633339250445941500662226024310135305773509006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14633339250445941500662226024310135305773509006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102433374753121590504635582170170947140414563048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14633339250445941500662226024310135305773509006875 + (920871174969050279409117474873954017224466996 : Int) * 7) * (102433374753121590504635582170170947140414563048125 : Int) = (14639785348670724852618089846634252983894080275847 : Int) * 7 * 14633339250445941500662226024310135305773509006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH4)) = N3.frac (14639785348670724852618089846634252983894080275847) (102433374753121590504635582170170947140414563048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102433374753121590504635582170170947140414563048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102433374753121590504635582170170947140414563048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14639785348670724852618089846634252983894080275847 : Int) * 102433374753121590504635582170170947140414563048125 = (14639785348670724852618089846634252983894080275847 : Int) * 102433374753121590504635582170170947140414563048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH4)) = q11EdgeS000G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 3 2 q11EdgeS000G020082F01LogH4 q11EdgeS000G020082F01LogH3 q11EdgeS000G020082F01LogH4_exact hBridge32
theorem q11EdgeS000G020082F01LogH2_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 2 4 = q11EdgeS000G020082F01LogH2 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH2 = N3.frac (3376948738587530179778903570797437998189215546384503026722217149620794656) (16877915922826770874903483241621326657683580445125554513566661071587671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH3 = N3.frac (14639785348670724852618089846634252983894080275847) (102433374753121590504635582170170947140414563048125) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102433374753121590504635582170170947140414563048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (14639785348670724852618089846634252983894080275847 : Int) * (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) = (1365554022176004798206922473172666652499457359392124008884935303260281 : Int) * 1153387865473864918380025 * 102433374753121590504635582170170947140414563048125 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH3) = N3.frac (1365554022176004798206922473172666652499457359392124008884935303260281) (16877915922826770874903483241621326657683580445125554513566661071587671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16877915922826770874903483241621326657683580445125554513566661071587671875 + (1365554022176004798206922473172666652499457359392124008884935303260281 : Int) * 5) * (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) = (3376948738587530179778903570797437998189215546384503026722217149620794656 : Int) * 5 * 16877915922826770874903483241621326657683580445125554513566661071587671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH3)) = N3.frac (3376948738587530179778903570797437998189215546384503026722217149620794656) (16877915922826770874903483241621326657683580445125554513566661071587671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3376948738587530179778903570797437998189215546384503026722217149620794656 : Int) * 16877915922826770874903483241621326657683580445125554513566661071587671875 = (3376948738587530179778903570797437998189215546384503026722217149620794656 : Int) * 16877915922826770874903483241621326657683580445125554513566661071587671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH3)) = q11EdgeS000G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 2 3 q11EdgeS000G020082F01LogH3 q11EdgeS000G020082F01LogH2 q11EdgeS000G020082F01LogH3_exact hBridge32
theorem q11EdgeS000G020082F01LogH1_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 1 5 = q11EdgeS000G020082F01LogH1 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH1 = N3.frac (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123) (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH2 = N3.frac (3376948738587530179778903570797437998189215546384503026722217149620794656) (16877915922826770874903483241621326657683580445125554513566661071587671875) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16877915922826770874903483241621326657683580445125554513566661071587671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (3376948738587530179778903570797437998189215546384503026722217149620794656 : Int) * (19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875 : Int) = (2204939537009925124985719843653406877156273292790457625734636685127100028597674073172520848416 : Int) * 1153387865473864918380025 * 16877915922826770874903483241621326657683580445125554513566661071587671875 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH2) = N3.frac (2204939537009925124985719843653406877156273292790457625734636685127100028597674073172520848416) (19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875 + (2204939537009925124985719843653406877156273292790457625734636685127100028597674073172520848416 : Int) * 3) * (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 : Int) = (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123 : Int) * 3 * 19466783419876526275444342724530072038113711057750701558005791796471751614466651511587886254296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH2)) = N3.frac (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123) (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123 : Int) * 58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 = (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123 : Int) * 58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH2)) = q11EdgeS000G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 1 4 q11EdgeS000G020082F01LogH2 q11EdgeS000G020082F01LogH1 q11EdgeS000G020082F01LogH2_exact hBridge32
theorem q11EdgeS000G020082F01LogH0_exact : hsum (q11EdgeS000G020082F01LogY ^ 2) 0 6 = q11EdgeS000G020082F01LogH0 := by
  have hBridge1 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt2 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge6 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge8 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F01LogH0 = N3.frac (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276) (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F01LogH1 = N3.frac (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123) (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625) := rfl
  have hInt19 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (652938409107205139961 : Int) * (19473398238487556050819299884061032258745179877629072930882995706527132914552444533807403816842123 : Int) * (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) = (4238309888583038599264542038725870111571182707360951515550351932723881704864203148771199210170311772734970801751792401 : Int) * 1153387865473864918380025 * 58400350259629578826333028173590216114341133173252104674017375389415254843399954534763658762890625 := rfl
  have hBridge23 : ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH1) = N3.frac (4238309888583038599264542038725870111571182707360951515550351932723881704864203148771199210170311772734970801751792401) (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 + (4238309888583038599264542038725870111571182707360951515550351932723881704864203148771199210170311772734970801751792401 : Int) * 1) * (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) = (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276 : Int) * 1 * 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH1)) = N3.frac (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276) (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276 : Int) * 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 = (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276 : Int) * 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F01LogY ^ 2) * q11EdgeS000G020082F01LogH1)) = q11EdgeS000G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 0 5 q11EdgeS000G020082F01LogH1 q11EdgeS000G020082F01LogH0 q11EdgeS000G020082F01LogH1_exact hBridge32
theorem q11EdgeS000G020082F01LogP0_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F01LogP0 := by
  have hBridge1 : q11EdgeS000G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082F01LogP1_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F01LogP1 := by
  have hBridge1 : q11EdgeS000G020082F01LogP1 = N3.frac (652938409107205139961) (1153387865473864918380025) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (652938409107205139961 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP0 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (652938409107205139961 : Int) * 1153387865473864918380025 = (652938409107205139961 : Int) * 1153387865473864918380025 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP0 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 0 q11EdgeS000G020082F01LogP0 q11EdgeS000G020082F01LogP1 q11EdgeS000G020082F01LogP0_exact hBridge19
theorem q11EdgeS000G020082F01LogP2_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F01LogP2 := by
  have hBridge1 : q11EdgeS000G020082F01LogP2 = N3.frac (426328566087447988057008266132057599081521) (1330303568222358318242020547664557755070319000625) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP1 = N3.frac (652938409107205139961) (1153387865473864918380025) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330303568222358318242020547664557755070319000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652938409107205139961 : Int) * (652938409107205139961 : Int) * (1330303568222358318242020547664557755070319000625 : Int) = (426328566087447988057008266132057599081521 : Int) * 1153387865473864918380025 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP1 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (426328566087447988057008266132057599081521) (1330303568222358318242020547664557755070319000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330303568222358318242020547664557755070319000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330303568222358318242020547664557755070319000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426328566087447988057008266132057599081521 : Int) * 1330303568222358318242020547664557755070319000625 = (426328566087447988057008266132057599081521 : Int) * 1330303568222358318242020547664557755070319000625 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP1 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 1 q11EdgeS000G020082F01LogP1 q11EdgeS000G020082F01LogP2 q11EdgeS000G020082F01LogP1_exact hBridge19
theorem q11EdgeS000G020082F01LogP3_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F01LogP3 := by
  have hBridge1 : q11EdgeS000G020082F01LogP3 = N3.frac (278366295698094257788971278313073700258269354058537083853760681) (1534355992984251897718498476511029696153052767738686773960605551962515625) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP2 = N3.frac (426328566087447988057008266132057599081521) (1330303568222358318242020547664557755070319000625) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (1330303568222358318242020547664557755070319000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534355992984251897718498476511029696153052767738686773960605551962515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426328566087447988057008266132057599081521 : Int) * (652938409107205139961 : Int) * (1534355992984251897718498476511029696153052767738686773960605551962515625 : Int) = (278366295698094257788971278313073700258269354058537083853760681 : Int) * 1330303568222358318242020547664557755070319000625 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP2 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (278366295698094257788971278313073700258269354058537083853760681) (1534355992984251897718498476511029696153052767738686773960605551962515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534355992984251897718498476511029696153052767738686773960605551962515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534355992984251897718498476511029696153052767738686773960605551962515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278366295698094257788971278313073700258269354058537083853760681 : Int) * 1534355992984251897718498476511029696153052767738686773960605551962515625 = (278366295698094257788971278313073700258269354058537083853760681 : Int) * 1534355992984251897718498476511029696153052767738686773960605551962515625 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP2 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 2 q11EdgeS000G020082F01LogP2 q11EdgeS000G020082F01LogP3 q11EdgeS000G020082F01LogP2_exact hBridge19
theorem q11EdgeS000G020082F01LogP4_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F01LogP4 := by
  have hBridge1 : q11EdgeS000G020082F01LogP4 = N3.frac (181756046262179506703506071315671626040139431144734824348456619180347736062803673441) (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP3 = N3.frac (278366295698094257788971278313073700258269354058537083853760681) (1534355992984251897718498476511029696153052767738686773960605551962515625) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (1534355992984251897718498476511029696153052767738686773960605551962515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278366295698094257788971278313073700258269354058537083853760681 : Int) * (652938409107205139961 : Int) * (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 : Int) = (181756046262179506703506071315671626040139431144734824348456619180347736062803673441 : Int) * 1534355992984251897718498476511029696153052767738686773960605551962515625 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP3 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (181756046262179506703506071315671626040139431144734824348456619180347736062803673441) (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181756046262179506703506071315671626040139431144734824348456619180347736062803673441 : Int) * 1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 = (181756046262179506703506071315671626040139431144734824348456619180347736062803673441 : Int) * 1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP3 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 3 q11EdgeS000G020082F01LogP3 q11EdgeS000G020082F01LogP4 q11EdgeS000G020082F01LogP3_exact hBridge19
theorem q11EdgeS000G020082F01LogP5_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F01LogP5 := by
  have hBridge1 : q11EdgeS000G020082F01LogP5 = N3.frac (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801) (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP4 = N3.frac (181756046262179506703506071315671626040139431144734824348456619180347736062803673441) (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181756046262179506703506071315671626040139431144734824348456619180347736062803673441 : Int) * (652938409107205139961 : Int) * (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 : Int) = (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801 : Int) * 1769707583625138752313122065866370185283064641613700141636890163315613783133331955598898750390625 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP4 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801) (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801 : Int) * 2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 = (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801 : Int) * 2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP4 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 4 q11EdgeS000G020082F01LogP4 q11EdgeS000G020082F01LogP5 q11EdgeS000G020082F01LogP4_exact hBridge19
theorem q11EdgeS000G020082F01LogP6_exact : (q11EdgeS000G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F01LogP6 := by
  have hBridge1 : q11EdgeS000G020082F01LogP6 = N3.frac (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761) (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625) := rfl
  have hBridge2 : q11EdgeS000G020082F01LogP5 = N3.frac (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801) (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625) := rfl
  have hBridge3 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hInt4 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge8 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge10 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge9.trans hBridge8
  have hInt11 : (2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118675503692043066357687033843750474377901434392157804856801945825642177345165010761184450266307343475801 : Int) * (652938409107205139961 : Int) * (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 : Int) = (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761 : Int) * 2041159252390310085530233313104625335716840667535487323961942396428696841832845872382650884206107158436252481210947265625 * 1153387865473864918380025 := rfl
  have hBridge15 : (q11EdgeS000G020082F01LogP5 * (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761) (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761 : Int) * 2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 = (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761 : Int) * 2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 := rfl
  have hBridge19 : (q11EdgeS000G020082F01LogP5 * (q11EdgeS000G020082F01LogY ^ 2)) = q11EdgeS000G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01LogY ^ 2) 5 q11EdgeS000G020082F01LogP5 q11EdgeS000G020082F01LogP6 q11EdgeS000G020082F01LogP5_exact hBridge19
def q11EdgeS000G020082F01LogPositive : QI := ⟨((2996162396961 : Rat) / 1099511627776), ((2996162396963 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082F01LogPositive_exact : logPos q11EdgeS000G020082F01LogArgument q11EdgeS000G020082F01LogK = q11EdgeS000G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082F01LogArgument q11EdgeS000G020082F01LogK q11EdgeS000G020082F01LogDown q11EdgeS000G020082F01LogUp q11EdgeS000G020082F01LogY q11EdgeS000G020082F01LogH0 q11EdgeS000G020082F01LogP6 q11EdgeS000G020082F01LogPositive
    q11EdgeS000G020082F01LogDown_exact q11EdgeS000G020082F01LogUp_exact q11EdgeS000G020082F01LogY_exact q11EdgeS000G020082F01LogH0_exact q11EdgeS000G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01LogDown = N3.frac (524203154357) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082F01LogUp = N3.frac (1048406308715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F01LogY = N3.frac (-25552659531) (1073958968245) := rfl
  have hBridge7 : q11EdgeS000G020082F01LogH0 = N3.frac (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276) (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875) := rfl
  have hBridge8 : q11EdgeS000G020082F01LogP6 = N3.frac (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761) (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524203154357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524203154356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073958968245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073958968244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25552659531 : Int) * 1 < (0 : Int) * 1073958968245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25552659530 rfl
  have hBridge16 : q11EdgeS000G020082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082F01LogY) = N3.frac (25552659531) (1073958968245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25552659531) (1073958968245))
  have hInt18 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25552659531 : Int) * (22456990086181993979431830986189604562996818525597721515096916712648389141866168799357930925477349054571512264122171714276 : Int) * (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) = (-573835821763250839859113394014038928409781744820791986144624989226168049057703469297368260343338434043910591976904800403213240164556 : Int) * 1073958968245 * 22452751776293410940832566444150878692885247342890360563581366360715665260161304596209159726267178742798777293320419921875 := rfl
  have hBridge22 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0) = N3.frac (-573835821763250839859113394014038928409781744820791986144624989226168049057703469297368260343338434043910591976904800403213240164556) (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-573835821763250839859113394014038928409781744820791986144624989226168049057703469297368260343338434043910591976904800403213240164556 : Int) * (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) = (-1147671643526501679718226788028077856819563489641583972289249978452336098115406938594736520686676868087821183953809600806426480329112 : Int) * 1 * 24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) = N3.frac (-1147671643526501679718226788028077856819563489641583972289249978452336098115406938594736520686676868087821183953809600806426480329112) (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2528366089443988033366957079473506188455211813662333465664467473628618785335114270801635814878245297022978685268352864113487205277959785611883132872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25552659531 : Int) * (77487794580678849690317245968783038284756440741676466859606671765970972844142995293868852297715193291042357420574346421583761 : Int) * (2528366089443988033366957079473506188455211813662333465664467473628618785335114270801635814878245297022978685268352864113487205277959785611883132872314453125 : Int) = (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 1073958968245 * 2354248313206689658772250331517604923276173627016698953665589419409317114226873868626284162715614733949177353906880744447865556524905078369140625 := rfl
  have hBridge32 : ((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) = N3.frac (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091) (2528366089443988033366957079473506188455211813662333465664467473628618785335114270801635814878245297022978685268352864113487205277959785611883132872314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073958968245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25552659531 : Int) * (-25552659531 : Int) * (1153387865473864918380025 : Int) = (652938409107205139961 : Int) * 1073958968245 * 1073958968245 := rfl
  have hBridge37 : (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) = N3.frac (652938409107205139961) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082F01LogY ^ 2) = (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogY) := pow_two q11EdgeS000G020082F01LogY
  have hBridge39 : (q11EdgeS000G020082F01LogY ^ 2) = N3.frac (652938409107205139961) (1153387865473864918380025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153387865473864918380025 - (652938409107205139961 : Int) * 1) * (1153387865473864918380025 : Int) = (1152734927064757713240064 : Int) * 1 * 1153387865473864918380025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2)) = N3.frac (1152734927064757713240064) (1153387865473864918380025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2528366089443988033366957079473506188455211813662333465664467473628618785335114270801635814878245297022978685268352864113487205277959785611883132872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153387865473864918380025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2526934769259772370009562460806995536095714336536288845870670747265896073711768490879545784383461116913513930375693781597014892078972630585258803200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152734927064757713240064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 1153387865473864918380025 * (2526934769259772370009562460806995536095714336536288845870670747265896073711768490879545784383461116913513930375693781597014892078972630585258803200000000000 : Int) = (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 2528366089443988033366957079473506188455211813662333465664467473628618785335114270801635814878245297022978685268352864113487205277959785611883132872314453125 * (1152734927064757713240064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))) = N3.frac (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091) (2526934769259772370009562460806995536095714336536288845870670747265896073711768490879545784383461116913513930375693781597014892078972630585258803200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2526934769259772370009562460806995536095714336536288845870670747265896073711768490879545784383461116913513930375693781597014892078972630585258803200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * (1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 : Int) = (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 1 * 2526934769259772370009562460806995536095714336536288845870670747265896073711768490879545784383461116913513930375693781597014892078972630585258803200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2)))) = N3.frac (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091) (1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G020082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G020082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048406308715 : Int) * 549755813888 - (524203154357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048406308714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524203154357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048406308714 : Int) = (1 : Int) * 1099511627776 * (524203154357 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) / q11EdgeS000G020082F01LogDown) = N3.frac (1) (1048406308714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1147671643526501679718226788028077856819563489641583972289249978452336098115406938594736520686676868087821183953809600806426480329112 : Int) * 1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 - (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375) * (2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000 : Int) = (-132296118829481252756417010928776713093289329905819911942559708438192123221005527630943845139942919072875724736318801467811181855128638814040946377647641717 : Int) * 24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 * 1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) = N3.frac (-132296118829481252756417010928776713093289329905819911942559708438192123221005527630943845139942919072875724736318801467811181855128638814040946377647641717) (2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-132296118829481252756417010928776713093289329905819911942559708438192123221005527630943845139942919072875724736318801467811181855128638814040946377647641717 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000) * (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Int) = (369847158621302262006065943952704941319851696542928197898933943714612853516644060298400394313227937622495198022634804720030872038405885676985928232511613156890980607 : Int) * 2779628246185749607010518706887695089705285770189917730457737821992485681082945339967500362821807228604865323413263159756716381286869893643784683520000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogK : Rat) * L2.lo)) = N3.frac (369847158621302262006065943952704941319851696542928197898933943714612853516644060298400394313227937622495198022634804720030872038405885676985928232511613156890980607) (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1147671643526501679718226788028077856819563489641583972289249978452336098115406938594736520686676868087821183953809600806426480329112 : Int) * 1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 + (1980019232728153556989401373617895231698119557531435879818534060211926780715232686222766074529243383371860751267547648583578034631476091 : Int) * 24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375) * (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) = (-661480594147406263738524631523864187212679819309505864615439911925269026749019888830056836523979476267477770041950652904874972747757145801366015126345734583 : Int) * 24113334131929162664408337799655686096121194458552159367019880938861546362611624186417965517840305907823171085581931909487018505859375 * 1263467384629886185004781230403497768047857168268144422935335373632948036855884245439772892191730558456756965187846890798507446039486315292629401600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) = N3.frac (-661480594147406263738524631523864187212679819309505864615439911925269026749019888830056836523979476267477770041950652904874972747757145801366015126345734583) (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048406308714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-661480594147406263738524631523864187212679819309505864615439911925269026749019888830056836523979476267477770041950652904874972747757145801366015126345734583 : Int) * 1048406308714 + (1 : Int) * 13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000) * (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) = (-661480594134149818107272624735730038855656872513565711955991854070353129198399201841333037096125681798872353283584430778335809268749711994106776726345734583 : Int) * 13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 * 1048406308714 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) / q11EdgeS000G020082F01LogDown)) = N3.frac (-661480594134149818107272624735730038855656872513565711955991854070353129198399201841333037096125681798872353283584430778335809268749711994106776726345734583) (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-661480594134149818107272624735730038855656872513565711955991854070353129198399201841333037096125681798872353283584430778335809268749711994106776726345734583 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000) * (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Int) = (369847158621431719483901930230359907323279432394034523578142072655280879312696630540131213670896373368245747609104001215468542023514857798775305994109561124419063553 : Int) * 13898141230928748035052593534438475448526428850949588652288689109962428405414726699837501814109036143024326617066315798783581906434349468218923417600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) / q11EdgeS000G020082F01LogDown)) + ((q11EdgeS000G020082F01LogK : Rat) * L2.hi)) = N3.frac (369847158621431719483901930230359907323279432394034523578142072655280879312696630540131213670896373368245747609104001215468542023514857798775305994109561124419063553) (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996162396961 : Int) * 135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 ≤ (369847158621302262006065943952704941319851696542928197898933943714612853516644060298400394313227937622495198022634804720030872038405885676985928232511613156890980607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110928874290273465158922680239885871227200735122081183933150421060402152634252467689890229100679768681303817839593270307034452362764833241271922956820158575418540032 rfl
  have hInt115 : (369847158621302262006065943952704941319851696542928197898933943714612853516644060298400394313227937622495198022634804720030872038405885676985928232511613156890980607 : Int) * 1099511627776 < ((2996162396961 : Int)+1) * 135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24795161168015089870887803494864865574815171625473392749356308529074687262375722738210374552728787402918121780194969915461464692258110784303501043179841424581459967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogK : Rat) * L2.lo))) = N3.frac (2996162396961) 1099511627776 := root129_rdn_cert (2996162396961 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996162396963 : Int)-1) * 135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 < (369847158621431719483901930230359907323279432394034523578142072655280879312696630540131213670896373368245747609104001215468542023514857798775305994109561124419063553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117544841015205624223922963023906175661253746371045257495839259325045014491655272838022160353122463262431781401272112960402153678585149696431531594973429524624048127 rfl
  have hInt119 : (369847158621431719483901930230359907323279432394034523578142072655280879312696630540131213670896373368245747609104001215468542023514857798775305994109561124419063553 : Int) * 1099511627776 ≤ (2996162396963 : Int) * 135724035458288555029810483734750736802015906747554576682506729589476839896628190428100603653408556084221939619788240222495917055022944025575424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18179194443082930805887520710844561140762160376509319186667470264431825404972917590078443300286092821790158218516127262093763376437794329143892405026570475375951872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) / q11EdgeS000G020082F01LogDown)) + ((q11EdgeS000G020082F01LogK : Rat) * L2.hi))) = N3.frac (2996162396963) 1099511627776 := root129_rup_cert (2996162396963 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082F01LogPositive.lo = N3.frac (2996162396961) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082F01LogPositive.hi = N3.frac (2996162396963) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996162396961 : Int) * 1099511627776 = (2996162396961 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogK : Rat) * L2.lo))) = q11EdgeS000G020082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996162396963 : Int) * 1099511627776 = (2996162396963 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082F01LogY * q11EdgeS000G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082F01LogY) * q11EdgeS000G020082F01LogP6) / ((1 : Rat) - (q11EdgeS000G020082F01LogY ^ 2))))) + ((q11EdgeS000G020082F01LogUp - q11EdgeS000G020082F01LogDown) / q11EdgeS000G020082F01LogDown)) + ((q11EdgeS000G020082F01LogK : Rat) * L2.hi))) = q11EdgeS000G020082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082F01LogValue : QI := ⟨((2996162396961 : Rat) / 1099511627776), ((2996162396963 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082F01LogValue_exact : logI q11EdgeS000G020082F01LogArgument = q11EdgeS000G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082F01LogArgument q11EdgeS000G020082F01LogK q11EdgeS000G020082F01LogPositive q11EdgeS000G020082F01LogValue q11EdgeS000G020082F01LogK_exact q11EdgeS000G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01LogArgument = N3.frac (381596632730974222852493456448969253928010601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (381596632730974222852493456448969253928010601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381596632730974222852493456448969253928010600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F01LogPositive.lo = N3.frac (2996162396961) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082F01LogPositive.hi = N3.frac (2996162396963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G020082F01LogValue.lo = N3.frac (2996162396961) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082F01LogValue.hi = N3.frac (2996162396963) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996162396961 : Int) * 1099511627776 = (2996162396961 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082F01LogPositive.lo = q11EdgeS000G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996162396963 : Int) * 1099511627776 = (2996162396963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G020082F01LogPositive.hi = q11EdgeS000G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082F01AtanMagnitude : Rat := ((19533668778079534195949 : Rat) / 180046658550000000000)
def q11EdgeS000G020082F01AtanReduced : Rat := ((180046658550000000000 : Rat) / 19533668778079534195949)
def q11EdgeS000G020082F01AtanRatio : Rat := ((180046658550000000000 : Rat) / 19533668778079534195949)
def q11EdgeS000G020082F01AtanDown : Rat := ((10134470737 : Rat) / 1099511627776)
def q11EdgeS000G020082F01AtanUp : Rat := ((5067235369 : Rat) / 549755813888)
def q11EdgeS000G020082F01AtanIndex : Nat := 0
theorem q11EdgeS000G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082F01AtanArgument = q11EdgeS000G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082F01AtanArgument = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (19533668778079534195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533668778079534195949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082F01AtanMagnitude = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19533668778079534195949 : Int) * 180046658550000000000 = (19533668778079534195949 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082F01AtanArgument = q11EdgeS000G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082F01AtanMagnitude = q11EdgeS000G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G020082F01AtanMagnitude = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (19533668778079534195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19353622119529534195948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (19533668778079534195949 : Int) = (180046658550000000000 : Int) * 1 * (19533668778079534195949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082F01AtanMagnitude) = N3.frac (180046658550000000000) (19533668778079534195949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082F01AtanReduced = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hInt14 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 19533668778079534195949 = (180046658550000000000 : Int) * 19533668778079534195949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082F01AtanMagnitude) = q11EdgeS000G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082F01AtanIndex_exact : atIdx q11EdgeS000G020082F01AtanReduced = q11EdgeS000G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G020082F01AtanReduced = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19533668778079534195949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19533668778079534195948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 19533668778079534195949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18093295509679534195948 rfl
  have hBridge13 : q11EdgeS000G020082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082F01AtanIndex]
theorem q11EdgeS000G020082F01AtanRatio_exact : (q11EdgeS000G020082F01AtanReduced - (q11EdgeS000G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082F01AtanReduced * ((q11EdgeS000G020082F01AtanIndex : Rat) / 4)) = q11EdgeS000G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G020082F01AtanReduced = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 19533668778079534195949) * (19533668778079534195949 : Int) = (180046658550000000000 : Int) * 19533668778079534195949 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082F01AtanReduced - ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (19533668778079534195949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19533668778079534195949 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082F01AtanReduced * ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082F01AtanReduced * ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (19533668778079534195949 : Int) = (180046658550000000000 : Int) * 19533668778079534195949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F01AtanReduced - ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F01AtanReduced * ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (19533668778079534195949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082F01AtanRatio = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hInt35 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19533668778079534195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 19533668778079534195949 = (180046658550000000000 : Int) * 19533668778079534195949 := rfl
  have hBridge38 : ((q11EdgeS000G020082F01AtanReduced - ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F01AtanReduced * ((q11EdgeS000G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082F01AtanDown_exact : rdn q11EdgeS000G020082F01AtanRatio = q11EdgeS000G020082F01AtanDown := by
  have hBridge1 : q11EdgeS000G020082F01AtanRatio = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hInt2 : 0 < (19533668778079534195949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10134470737 : Int) * 19533668778079534195949 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242581517364035555587 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((10134470737 : Int)+1) * 19533668778079534195949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19291087260715498640361 rfl
  have hBridge5 : (rdn q11EdgeS000G020082F01AtanRatio) = N3.frac (10134470737) 1099511627776 := root129_rdn_cert (10134470737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10134470737 : Int) * 1099511627776 = (10134470737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082F01AtanRatio) = q11EdgeS000G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082F01AtanUp_exact : rup q11EdgeS000G020082F01AtanRatio = q11EdgeS000G020082F01AtanUp := by
  have hBridge1 : q11EdgeS000G020082F01AtanRatio = N3.frac (180046658550000000000) (19533668778079534195949) := rfl
  have hInt2 : 0 < (19533668778079534195949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10134470738 : Int)-1) * 19533668778079534195949 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242581517364035555586 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (10134470738 : Int) * 19533668778079534195949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19291087260715498640362 rfl
  have hBridge5 : (rup q11EdgeS000G020082F01AtanRatio) = N3.frac (10134470738) 1099511627776 := root129_rup_cert (10134470738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F01AtanUp = N3.frac (5067235369) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10134470738 : Int) * 549755813888 = (5067235369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082F01AtanRatio) = q11EdgeS000G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082F01AtanH0 : Rat := ((8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G020082F01AtanH1 : Rat := ((2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G020082F01AtanH2 : Rat := ((1224350717749162086264796290911912810346987726337928131543347866028038751013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G020082F01AtanH3 : Rat := ((144679101997960259610840856584572813890715051751679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G020082F01AtanH4 : Rat := ((13297259648286848937859415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F01AtanP1 : Rat := ((102707497119109323169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082F01AtanP2 : Rat := ((10548829964471849918291226851777280202561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082F01AtanP3 : Rat := ((1083443923185966629360454787326250434418523829475703930435809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082F01AtanP4 : Rat := ((111277813619339170409385533330090557566744761390486968413073128844115269190958721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082F01AtanP5 : Rat := ((11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082F01AtanP6 : Rat := ((1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082F01AtanH6_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 6 0 = q11EdgeS000G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082F01AtanH5_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 5 1 = q11EdgeS000G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102707497119109323169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH6)) = q11EdgeS000G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 5 0 q11EdgeS000G020082F01AtanH6 q11EdgeS000G020082F01AtanH5 q11EdgeS000G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab72714a789876e4 : q11EdgeS000G020082F01AtanH4 = N3.frac (13297259648286848937859415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanH4_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 4 2 = q11EdgeS000G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH4 = N3.frac (13297259648286848937859415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab72714a789876e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102707497119109323169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-102707497119109323169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH5) = N3.frac (-102707497119109323169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-102707497119109323169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297259648286848937859415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH5)) = N3.frac (13297259648286848937859415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297259648286848937859415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297259648286848937859415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH5)) = q11EdgeS000G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 4 1 q11EdgeS000G020082F01AtanH5 q11EdgeS000G020082F01AtanH4 q11EdgeS000G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ba586d6bdc63bd6 : q11EdgeS000G020082F01AtanH3 = N3.frac (144679101997960259610840856584572813890715051751679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanH3_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 3 3 = q11EdgeS000G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH3 = N3.frac (144679101997960259610840856584572813890715051751679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ba586d6bdc63bd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH4 = N3.frac (13297259648286848937859415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab72714a789876e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102707497119109323169 : Int) * (13297259648286848937859415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1365728257018470189134550619886436460324286135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH4) = N3.frac (-1365728257018470189134550619886436460324286135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1365728257018470189134550619886436460324286135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144679101997960259610840856584572813890715051751679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH4)) = N3.frac (144679101997960259610840856584572813890715051751679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144679101997960259610840856584572813890715051751679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144679101997960259610840856584572813890715051751679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH4)) = q11EdgeS000G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 3 2 q11EdgeS000G020082F01AtanH4 q11EdgeS000G020082F01AtanH3 q11EdgeS000G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_877d8f95588c3581 : q11EdgeS000G020082F01AtanH2 = N3.frac (1224350717749162086264796290911912810346987726337928131543347866028038751013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanH2_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 2 4 = q11EdgeS000G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH2 = N3.frac (1224350717749162086264796290911912810346987726337928131543347866028038751013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_877d8f95588c3581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH3 = N3.frac (144679101997960259610840856584572813890715051751679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ba586d6bdc63bd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-102707497119109323169 : Int) * (144679101997960259610840856584572813890715051751679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-14859628451650827285775420585944224291722839375161286985046293549350751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH3) = N3.frac (-14859628451650827285775420585944224291722839375161286985046293549350751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-14859628451650827285775420585944224291722839375161286985046293549350751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224350717749162086264796290911912810346987726337928131543347866028038751013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH3)) = N3.frac (1224350717749162086264796290911912810346987726337928131543347866028038751013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224350717749162086264796290911912810346987726337928131543347866028038751013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224350717749162086264796290911912810346987726337928131543347866028038751013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH3)) = q11EdgeS000G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 2 3 q11EdgeS000G020082F01AtanH3 q11EdgeS000G020082F01AtanH2 q11EdgeS000G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c57773ed28d8ec31 : q11EdgeS000G020082F01AtanH1 = N3.frac (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanH1_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 1 5 = q11EdgeS000G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH1 = N3.frac (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c57773ed28d8ec31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH2 = N3.frac (1224350717749162086264796290911912810346987726337928131543347866028038751013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_877d8f95588c3581
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102707497119109323169 : Int) * (1224350717749162086264796290911912810346987726337928131543347866028038751013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-125749997816001497040137357466322289755154371501459942678764821041924155642471628470662543120197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH2) = N3.frac (-125749997816001497040137357466322289755154371501459942678764821041924155642471628470662543120197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-125749997816001497040137357466322289755154371501459942678764821041924155642471628470662543120197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH2)) = N3.frac (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH2)) = q11EdgeS000G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 1 4 q11EdgeS000G020082F01AtanH2 q11EdgeS000G020082F01AtanH1 q11EdgeS000G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8464c971071a6a1 : q11EdgeS000G020082F01AtanH0 = N3.frac (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanH0_exact : hsum (-q11EdgeS000G020082F01AtanDown ^ 2) 0 6 = q11EdgeS000G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge8 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (-102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F01AtanH0 = N3.frac (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8464c971071a6a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F01AtanH1 = N3.frac (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c57773ed28d8ec31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102707497119109323169 : Int) * (2466939276490835143669209933268366370076368568950432489346154292213621859120997363648050547868625083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-253373158633200088567745875607529409526086288944488473137293796444915931553413005765895525961417832589278820166746448027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH1) = N3.frac (-253373158633200088567745875607529409526086288944488473137293796444915931553413005765895525961417832589278820166746448027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-253373158633200088567745875607529409526086288944488473137293796444915931553413005765895525961417832589278820166746448027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH1)) = N3.frac (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F01AtanDown ^ 2)) * q11EdgeS000G020082F01AtanH1)) = q11EdgeS000G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F01AtanDown ^ 2) 0 5 q11EdgeS000G020082F01AtanH1 q11EdgeS000G020082F01AtanH0 q11EdgeS000G020082F01AtanH1_exact hBridge33
theorem q11EdgeS000G020082F01AtanP0_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0a3ce3ac2abfc241 : q11EdgeS000G020082F01AtanP1 = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP1_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP1 = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a3ce3ac2abfc241
  have hBridge2 : q11EdgeS000G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP0 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102707497119109323169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (102707497119109323169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP0 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 0 q11EdgeS000G020082F01AtanP0 q11EdgeS000G020082F01AtanP1 q11EdgeS000G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4c75bbad4251b79 : q11EdgeS000G020082F01AtanP2 = N3.frac (10548829964471849918291226851777280202561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP2_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP2 = N3.frac (10548829964471849918291226851777280202561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c75bbad4251b79
  have hBridge2 : q11EdgeS000G020082F01AtanP1 = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a3ce3ac2abfc241
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102707497119109323169 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10548829964471849918291226851777280202561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP1 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (10548829964471849918291226851777280202561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10548829964471849918291226851777280202561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10548829964471849918291226851777280202561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP1 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 1 q11EdgeS000G020082F01AtanP1 q11EdgeS000G020082F01AtanP2 q11EdgeS000G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0091345732d1ce89 : q11EdgeS000G020082F01AtanP3 = N3.frac (1083443923185966629360454787326250434418523829475703930435809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP3_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP3 = N3.frac (1083443923185966629360454787326250434418523829475703930435809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0091345732d1ce89
  have hBridge2 : q11EdgeS000G020082F01AtanP2 = N3.frac (10548829964471849918291226851777280202561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c75bbad4251b79
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10548829964471849918291226851777280202561 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1083443923185966629360454787326250434418523829475703930435809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP2 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (1083443923185966629360454787326250434418523829475703930435809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1083443923185966629360454787326250434418523829475703930435809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1083443923185966629360454787326250434418523829475703930435809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP2 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 2 q11EdgeS000G020082F01AtanP2 q11EdgeS000G020082F01AtanP3 q11EdgeS000G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8822b934cdc7ad52 : q11EdgeS000G020082F01AtanP4 = N3.frac (111277813619339170409385533330090557566744761390486968413073128844115269190958721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP4_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP4 = N3.frac (111277813619339170409385533330090557566744761390486968413073128844115269190958721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8822b934cdc7ad52
  have hBridge2 : q11EdgeS000G020082F01AtanP3 = N3.frac (1083443923185966629360454787326250434418523829475703930435809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0091345732d1ce89
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1083443923185966629360454787326250434418523829475703930435809 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (111277813619339170409385533330090557566744761390486968413073128844115269190958721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP3 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (111277813619339170409385533330090557566744761390486968413073128844115269190958721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111277813619339170409385533330090557566744761390486968413073128844115269190958721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (111277813619339170409385533330090557566744761390486968413073128844115269190958721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP3 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 3 q11EdgeS000G020082F01AtanP3 q11EdgeS000G020082F01AtanP4 q11EdgeS000G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c08d0479e80a3ca6 : q11EdgeS000G020082F01AtanP5 = N3.frac (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP5_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP5 = N3.frac (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c08d0479e80a3ca6
  have hBridge2 : q11EdgeS000G020082F01AtanP4 = N3.frac (111277813619339170409385533330090557566744761390486968413073128844115269190958721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8822b934cdc7ad52
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111277813619339170409385533330090557566744761390486968413073128844115269190958721 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP4 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP4 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 4 q11EdgeS000G020082F01AtanP4 q11EdgeS000G020082F01AtanP5 q11EdgeS000G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22b37fa102082a0c : q11EdgeS000G020082F01AtanP6 = N3.frac (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanP6_exact : (q11EdgeS000G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G020082F01AtanP6 = N3.frac (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22b37fa102082a0c
  have hBridge2 : q11EdgeS000G020082F01AtanP5 = N3.frac (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c08d0479e80a3ca6
  have hBridge3 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10134470737 : Int) * (10134470737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (102707497119109323169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F01AtanDown ^ 2) = (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanDown) := pow_two q11EdgeS000G020082F01AtanDown
  have hBridge10 : (q11EdgeS000G020082F01AtanDown ^ 2) = N3.frac (102707497119109323169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11429065721729062050730072232855539471141941853531956208622109264533404866008286286184668472527906849 : Int) * (102707497119109323169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F01AtanP5 * (q11EdgeS000G020082F01AtanDown ^ 2)) = N3.frac (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F01AtanP5 * (q11EdgeS000G020082F01AtanDown ^ 2)) = q11EdgeS000G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F01AtanDown ^ 2) 5 q11EdgeS000G020082F01AtanP5 q11EdgeS000G020082F01AtanP6 q11EdgeS000G020082F01AtanP5_exact hBridge19
def q11EdgeS000G020082F01AtanSeries : QI := ⟨((1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Rat) / (45045 * 2 ^ 520)), ((1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082F01AtanShifted : QI := ⟨((1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Rat) / (45045 * 2 ^ 520)), ((1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082F01AtanPositive : QI := ⟨((4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G020082F01AtanValue : QI := ⟨((858487321213 : Rat) / 549755813888), ((429243660607 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_297a936a70c657b7 : q11EdgeS000G020082F01AtanSeries.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16416897262b1423 : q11EdgeS000G020082F01AtanSeries.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanSeries_exact : atser q11EdgeS000G020082F01AtanRatio = q11EdgeS000G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082F01AtanRatio q11EdgeS000G020082F01AtanDown q11EdgeS000G020082F01AtanUp q11EdgeS000G020082F01AtanH0 q11EdgeS000G020082F01AtanP6 q11EdgeS000G020082F01AtanSeries
    q11EdgeS000G020082F01AtanDown_exact q11EdgeS000G020082F01AtanUp_exact q11EdgeS000G020082F01AtanH0_exact q11EdgeS000G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01AtanDown = N3.frac (10134470737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082F01AtanUp = N3.frac (5067235369) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G020082F01AtanH0 = N3.frac (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8464c971071a6a1
  have hBridge7 : q11EdgeS000G020082F01AtanP6 = N3.frac (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22b37fa102082a0c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10134470737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10134470737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10134470737 : Int) * (8947242454412505063069192185114828615142904485864314983485097376616899094356801326385955253589716168092815212065403318099813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (90675566831087589088539067606275317584936000585177930352680357638919431931440804879181249485296392709672408866625279257385257293672181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) = N3.frac (90675566831087589088539067606275317584936000585177930352680357638919431931440804879181249485296392709672408866625279257385257293672181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10134470737 : Int) * (1173850734688598757957339818925455667635596450055888733403731297542263683263069695894751092881195072217399008248669484481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) = N3.frac (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat)) = N3.frac (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((90675566831087589088539067606275317584936000585177930352680357638919431931440804879181249485296392709672408866625279257385257293672181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) - ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat))) = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((90675566831087589088539067606275317584936000585177930352680357638919431931440804879181249485296392709672408866625279257385257293672181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11896355920307554920053206289264909248043750202632486383208109241553111318767416505836843982703240476975831951348962509657570132497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1425060441353817412391047196186692876849701096901326583757403837745729870519863651543381885919694508634173177592011276042711973657568550388047696326002130270233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) + ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat))) = N3.frac (1425060441353817412391047196186692876849701096901326583757403837745729870519863651543381885919694508634173177592011276042711973657568550388047696326002130270233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5067235369 : Int) * 1099511627776 - (10134470737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082F01AtanUp - q11EdgeS000G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1425060441353817412391047196186692876849701096901326583757403837745729870519863651543381885919694508634173177592011276042711973657568550388047696326002130270233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) + ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F01AtanUp - q11EdgeS000G020082F01AtanDown)) = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082F01AtanSeries.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_297a936a70c657b7
  have hBridge52 : q11EdgeS000G020082F01AtanSeries.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16416897262b1423
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) - ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat))) = q11EdgeS000G020082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanH0) + ((q11EdgeS000G020082F01AtanDown * q11EdgeS000G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F01AtanUp - q11EdgeS000G020082F01AtanDown)) = q11EdgeS000G020082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a24a839266769c6b : q11EdgeS000G020082F01AtanShifted.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_997afcef2786a5bd : q11EdgeS000G020082F01AtanShifted.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanShifted_exact : atanS q11EdgeS000G020082F01AtanReduced = q11EdgeS000G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082F01AtanReduced q11EdgeS000G020082F01AtanRatio q11EdgeS000G020082F01AtanIndex q11EdgeS000G020082F01AtanSeries q11EdgeS000G020082F01AtanShifted
    q11EdgeS000G020082F01AtanIndex_exact q11EdgeS000G020082F01AtanRatio_exact q11EdgeS000G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01AtanSeries.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_297a936a70c657b7
  have hBridge5 : q11EdgeS000G020082F01AtanSeries.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16416897262b1423
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082F01AtanSeries.lo) = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082F01AtanSeries.hi) = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082F01AtanShifted.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a24a839266769c6b
  have hBridge17 : q11EdgeS000G020082F01AtanShifted.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997afcef2786a5bd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082F01AtanSeries.lo) = q11EdgeS000G020082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082F01AtanSeries.hi) = q11EdgeS000G020082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ba2ac36bc41cfd45 : q11EdgeS000G020082F01AtanPositive.lo = N3.frac (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cff5179fc1e3df95 : q11EdgeS000G020082F01AtanPositive.hi = N3.frac (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F01AtanPositive_exact : atanP q11EdgeS000G020082F01AtanMagnitude = q11EdgeS000G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082F01AtanMagnitude q11EdgeS000G020082F01AtanReduced q11EdgeS000G020082F01AtanShifted q11EdgeS000G020082F01AtanPositive
    q11EdgeS000G020082F01AtanReduced_exact q11EdgeS000G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01AtanMagnitude = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (19533668778079534195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19353622119529534195948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082F01AtanShifted.lo = N3.frac (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a24a839266769c6b
  have hBridge24 : q11EdgeS000G020082F01AtanShifted.hi = N3.frac (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997afcef2786a5bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1425060441494436575840031066249276924065734273143772187093747463236180595766188521518518228278013697046668173432905680155075734985894004452521237137623971248153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F01AtanShifted.hi) = N3.frac (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1425060441353817412391047113744946349118345500932606999151582748802540966276733015911184841956633069575976792142682475909255468215053127539737504399041112066023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F01AtanShifted.lo) = N3.frac (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082F01AtanPositive.lo = N3.frac (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba2ac36bc41cfd45
  have hBridge46 : q11EdgeS000G020082F01AtanPositive.hi = N3.frac (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cff5179fc1e3df95
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F01AtanShifted.hi) = q11EdgeS000G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F01AtanShifted.lo) = q11EdgeS000G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082F01AtanValue_exact : atanI q11EdgeS000G020082F01AtanArgument = q11EdgeS000G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082F01AtanArgument q11EdgeS000G020082F01AtanMagnitude q11EdgeS000G020082F01AtanPositive q11EdgeS000G020082F01AtanValue
    q11EdgeS000G020082F01AtanMagnitude_exact q11EdgeS000G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01AtanArgument = N3.frac (19533668778079534195949) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (19533668778079534195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533668778079534195949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F01AtanPositive.lo = N3.frac (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba2ac36bc41cfd45
  have hBridge10 : q11EdgeS000G020082F01AtanPositive.hi = N3.frac (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cff5179fc1e3df95
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716974642426 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1366808725478362164885246110923375566056577822884932387884856691013425521043000953823591624747076187685741673755203822883445456207986771442140273074040879040112748749737951232 rfl
  have hInt13 : (4605093724844503473522058953343898841851551726338788338404534243516816739175750516497396424748908178285184254103514526044615351930869034047765182703492307004048069609270999307 : Int) * 1099511627776 < ((1716974642426 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1582188873175272045809636486948608510175394996395264680960640502504381416137970352670746401429330867491492139975315045088758370214201379159603397431227959359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G020082F01AtanPositive.lo) = N3.frac (1716974642426) 1099511627776 := root129_rdn_cert (1716974642426 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716974642428 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1366808741690649643829844737268110640323704192460442006591508439168207290280351810943587544666517865508030685155444589460222394445774235199821063923306063545878453218101428223 rfl
  have hInt17 : (4605093724847185571228320511476180886481140579716087047923384932397184544845628322625037442053552747103092410094576905029413803309451302095832068320027511886354616636113749749 : Int) * 1099511627776 ≤ (1716974642428 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1582188856962984566865037860603873435908268626819755062253988754349599646900619495550750481509889189669203128575074278511981431976413915401922606581962774854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G020082F01AtanPositive.hi) = N3.frac (1716974642428) 1099511627776 := root129_rup_cert (1716974642428 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082F01AtanValue.lo = N3.frac (858487321213) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G020082F01AtanValue.hi = N3.frac (429243660607) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716974642426 : Int) * 549755813888 = (858487321213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082F01AtanPositive.lo) = q11EdgeS000G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716974642428 : Int) * 274877906944 = (429243660607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082F01AtanPositive.hi) = q11EdgeS000G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082F01 : EV := ⟨⟨((395149439 : Rat) / 268435456), ((1618532102149 : Rat) / 1099511627776)⟩, ⟨((2996162396961 : Rat) / 2199023255552), ((2996162396963 : Rat) / 2199023255552)⟩, ⟨((858487321213 : Rat) / 549755813888), ((429243660607 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G020082F01AtU_exact : edge q11EdgeS000G020082F01U q11EdgeS000G020082Y = q11EdgeS000G020082F01 := by
  refine q11Edge082_exact q11EdgeS000G020082F01U q11EdgeS000G020082Y q11EdgeS000G020082F01LogArgument q11EdgeS000G020082F01AtanArgument q11EdgeS000G020082F01LogValue q11EdgeS000G020082F01AtanValue q11EdgeS000G020082F01
    q11EdgeS000G020082F01LogArgument_exact q11EdgeS000G020082F01AtanArgument_exact q11EdgeS000G020082F01LogValue_exact q11EdgeS000G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F01U = N3.frac (19533668778079534195949) (5001236315068554005000) := rfl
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
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (19533668778079534195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533668778079534195949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082F01LogValue.lo = N3.frac (2996162396961) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082F01LogValue.hi = N3.frac (2996162396963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996162396961 : Int) * (2199023255552 : Int) = (2996162396961 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) = N3.frac (2996162396961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996162396963 : Int) * (2199023255552 : Int) = (2996162396963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) = N3.frac (2996162396963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082F01AtanValue.lo = N3.frac (858487321213) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G020082F01AtanValue.hi = N3.frac (429243660607) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996162396961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797139141409 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (797139141409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19533668778079534195949 : Int) * (797139141409 : Int) * (10997834963346939622136228085760000 : Int) = (15571051958326110048873441025952141 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (15571051958326110048873441025952141) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (858487321213 : Int) * (4296029282557398289896964096 : Int) = (241512146237408098158046875 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.lo) = N3.frac (241512146237408098158046875) (4296029282557398289896964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15571051958326110048873441025952141 : Int) * 4296029282557398289896964096 + (241512146237408098158046875 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (16189323052693874780158041025952141 : Int) * 10997834963346939622136228085760000 * 4296029282557398289896964096 := rfl
  have hBridge57 : ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.lo)) = N3.frac (16189323052693874780158041025952141) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996162396963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797139141411 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (797139141411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19533668778079534195949 : Int) * (797139141411 : Int) * (10997834963346939622136228085760000 : Int) = (15571051958365177386429600094344039 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (15571051958365177386429600094344039) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (429243660607 : Int) * (2148014641278699144948482048 : Int) = (120756073118844710531015625 : Int) * 1000247263013710801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.hi) = N3.frac (120756073118844710531015625) (2148014641278699144948482048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15571051958365177386429600094344039 : Int) * 2148014641278699144948482048 + (120756073118844710531015625 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (16189323052733662304348400094344039 : Int) * 10997834963346939622136228085760000 * 2148014641278699144948482048 := rfl
  have hBridge77 : ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.hi)) = N3.frac (16189323052733662304348400094344039) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1618532102144 : Int) * 10997834963346939622136228085760000 ≤ (16189323052693874780158041025952141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260304751087555395841699312828416 rfl
  have hInt80 : (16189323052693874780158041025952141 : Int) * 1099511627776 < ((1618532102144 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10737530212259384226294528772931583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.lo))) = N3.frac (1618532102144) 1099511627776 := root129_rdn_cert (1618532102144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1618532102149 : Int)-1) * 10997834963346939622136228085760000 < (16189323052733662304348400094344039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15810385418472680795467639947263 rfl
  have hInt84 : (16189323052733662304348400094344039 : Int) * 1099511627776 ≤ (1618532102149 : Int) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10982024577928466941340760445812736 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.hi))) = N3.frac (1618532102149) 1099511627776 := root129_rup_cert (1618532102149 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082F01.g.lo = N3.frac (395149439) (268435456) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (268435456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1618532102144 : Int) * 268435456 = (395149439 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.lo))) = q11EdgeS000G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082F01.g.hi = N3.frac (1618532102149) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1618532102149 : Int) * 1099511627776 = (1618532102149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F01AtanValue.hi))) = q11EdgeS000G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082F01.l.lo = N3.frac (2996162396961) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996162396961 : Int) * 2199023255552 = (2996162396961 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.lo) = q11EdgeS000G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082F01.l.hi = N3.frac (2996162396963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996162396963 : Int) * 2199023255552 = (2996162396963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F01LogValue.hi) = q11EdgeS000G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082F01.a.lo = N3.frac (858487321213) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858487321213 : Int) * 549755813888 = (858487321213 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G020082F01AtanValue.lo = q11EdgeS000G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082F01.a.hi = N3.frac (429243660607) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429243660607 : Int) * 274877906944 = (429243660607 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G020082F01AtanValue.hi = q11EdgeS000G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082F01_exact : edge (q11EdgeS000G020082X + frequencyEdge 1) q11EdgeS000G020082Y = q11EdgeS000G020082F01 := by
  rw [q11EdgeS000G020082F01U_exact]
  exact q11EdgeS000G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
