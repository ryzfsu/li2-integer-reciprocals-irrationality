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
def q11EdgeS004G013082F01U : Rat := ((20314918119720220024549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082F01LogArgument : Rat := ((427904451002553477195875426690423362162653401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082F01AtanArgument : Rat := ((20314918119720220024549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082F01U_exact : q11EdgeS004G013082X + frequencyEdge 1 = q11EdgeS004G013082F01U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 2 + (3 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (20314918119720220024549 : Int) * 5580025277611661005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G013082X + frequencyEdge 1) = N3.frac (20314918119720220024549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082F01U = N3.frac (20314918119720220024549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20314918119720220024549 : Int) * 5580025277611661005000 = (20314918119720220024549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X + frequencyEdge 1) = q11EdgeS004G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082F01LogArgument_exact : q11EdgeS004G013082F01U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082F01LogArgument := by
  have hBridge1 : q11EdgeS004G013082F01U = N3.frac (20314918119720220024549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20314918119720220024549 : Int) * (20314918119720220024549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (412695898210936919814272926690423362162653401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082F01U * q11EdgeS004G013082F01U) = N3.frac (412695898210936919814272926690423362162653401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01U ^ 2) = (q11EdgeS004G013082F01U * q11EdgeS004G013082F01U) := pow_two q11EdgeS004G013082F01U
  have hBridge8 : (q11EdgeS004G013082F01U ^ 2) = N3.frac (412695898210936919814272926690423362162653401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((412695898210936919814272926690423362162653401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082F01U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082F01LogArgument = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 = (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082F01U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082F01AtanArgument_exact : q11EdgeS004G013082F01U / q11EdgeS004G013082Y = q11EdgeS004G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G013082F01U = N3.frac (20314918119720220024549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20314918119720220024549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (20314918119720220024549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082F01U / q11EdgeS004G013082Y) = N3.frac (20314918119720220024549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082F01AtanArgument = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20314918119720220024549 : Int) * 3899814456050000000000 = (20314918119720220024549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082F01U / q11EdgeS004G013082Y) = q11EdgeS004G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082F01LogK : Int := 4
def q11EdgeS004G013082F01LogDown : Rat := ((944396383423 : Rat) / 1099511627776)
def q11EdgeS004G013082F01LogUp : Rat := ((14756193491 : Rat) / 17179869184)
def q11EdgeS004G013082F01LogY : Rat := ((-155115244353 : Rat) / 2043908011199)
theorem q11EdgeS004G013082F01LogK_exact : logRed q11EdgeS004G013082F01LogArgument = q11EdgeS004G013082F01LogK := by
  have hBridge1 : q11EdgeS004G013082F01LogArgument = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7217328940514069134399800617664494564906601 : Int) * 427904451002553477195875426690423362162653401 + (-99186135767369236837485765763059715564667036 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082F01LogArgument.num = (427904451002553477195875426690423362162653401 : Int) ∧ q11EdgeS004G013082F01LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (7217328940514069134399800617664494564906601) (-99186135767369236837485765763059715564667036) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 427904451002553477195875426690423362162653401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (427904451002553477195875426690423362162653401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 427904451002553477195875426690423362162653401 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (427904451002553477195875426690423362162653401 : Int) * 1 * (498186913580561511473353215280601760400000000 : Int) = (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082F01LogArgument / pow2z (4 : Int)) = N3.frac (427904451002553477195875426690423362162653401) (498186913580561511473353215280601760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (498186913580561511473353215280601760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498186913580561511473353215280601760399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (427904451002553477195875426690423362162653401 : Int) * 3 ≤ (4 : Int) * 498186913580561511473353215280601760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 709034301314585614305786581051136955112039797 rfl
  have hBridge42 : (q11EdgeS004G013082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (498186913580561511473353215280601760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498186913580561511473353215280601760399999999 rfl
  have hInt45 : (2 : Int) * 498186913580561511473353215280601760400000000 ≤ (427904451002553477195875426690423362162653401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287339525846537408640919849510066565687960203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 427904451002553477195875426690423362162653401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G013082F01LogDown_exact : rdn (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK) = q11EdgeS004G013082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogArgument = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (498186913580561511473353215280601760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427904451002553477195875426690423362162653401 : Int) * 1 * (498186913580561511473353215280601760400000000 : Int) = (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK) = N3.frac (427904451002553477195875426690423362162653401) (498186913580561511473353215280601760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (498186913580561511473353215280601760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (944396383423 : Int) * 498186913580561511473353215280601760400000000 ≤ (427904451002553477195875426690423362162653401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264273855100589648056904713150630759612466176 rfl
  have hInt18 : (427904451002553477195875426690423362162653401 : Int) * 1099511627776 < ((944396383423 : Int)+1) * 498186913580561511473353215280601760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233913058479971863416448502129971000787533823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK)) = N3.frac (944396383423) 1099511627776 := root129_rdn_cert (944396383423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F01LogDown = N3.frac (944396383423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (944396383423 : Int) * 1099511627776 = (944396383423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK)) = q11EdgeS004G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F01LogUp_exact : rup (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK) = q11EdgeS004G013082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogArgument = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (498186913580561511473353215280601760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427904451002553477195875426690423362162653401 : Int) * 1 * (498186913580561511473353215280601760400000000 : Int) = (427904451002553477195875426690423362162653401 : Int) * 31136682098785094467084575955037610025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK) = N3.frac (427904451002553477195875426690423362162653401) (498186913580561511473353215280601760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (498186913580561511473353215280601760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((944396383424 : Int)-1) * 498186913580561511473353215280601760400000000 < (427904451002553477195875426690423362162653401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264273855100589648056904713150630759612466175 rfl
  have hInt18 : (427904451002553477195875426690423362162653401 : Int) * 1099511627776 ≤ (944396383424 : Int) * 498186913580561511473353215280601760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233913058479971863416448502129971000787533824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK)) = N3.frac (944396383424) 1099511627776 := root129_rup_cert (944396383424 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F01LogUp = N3.frac (14756193491) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (944396383424 : Int) * 17179869184 = (14756193491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082F01LogArgument / pow2z q11EdgeS004G013082F01LogK)) = q11EdgeS004G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F01LogY_exact : logCoordinate q11EdgeS004G013082F01LogDown = q11EdgeS004G013082F01LogY := by
  have hBridge1 : q11EdgeS004G013082F01LogDown = N3.frac (944396383423) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((944396383423 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-155115244353 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082F01LogDown - (1 : Rat)) = N3.frac (-155115244353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((944396383423 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2043908011199 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082F01LogDown + (1 : Rat)) = N3.frac (2043908011199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155115244353 : Int) * 1099511627776 * (2043908011199 : Int) = (-155115244353 : Int) * 1099511627776 * (2043908011199 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082F01LogDown - (1 : Rat)) / (q11EdgeS004G013082F01LogDown + (1 : Rat))) = N3.frac (-155115244353) (2043908011199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082F01LogDown = ((q11EdgeS004G013082F01LogDown - (1 : Rat)) / (q11EdgeS004G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082F01LogDown = N3.frac (-155115244353) (2043908011199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt23 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155115244353 : Int) * 2043908011199 = (-155115244353 : Int) * 2043908011199 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082F01LogDown = q11EdgeS004G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082F01LogH0 : Rat := ((490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452 : Rat) / 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385)
def q11EdgeS004G013082F01LogH1 : Rat := ((117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089 : Rat) / 351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155)
def q11EdgeS004G013082F01LogH2 : Rat := ((5637022994459098201077264548288436341517055697542304656816538754012502701152 : Rat) / 28069120498423018954313118410163202383162066264581267516081065252071310128385)
def q11EdgeS004G013082F01LogH3 : Rat := ((192836094892204642963599645001434264421876884902455 : Rat) / 1343804554763365180561038680137900268666354061830477)
def q11EdgeS004G013082F01LogH4 : Rat := ((46169706191954184689091092 : Rat) / 413578435866101699432342499)
def q11EdgeS004G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F01LogP1 : Rat := ((24060739030690898388609 : Rat) / 4177559958243451509417601)
def q11EdgeS004G013082F01LogP2 : Rat := ((578919162703012392549614688001922512780954881 : Rat) / 17452007204719028318974528313479224268394208595201)
def q11EdgeS004G013082F01LogP3 : Rat := ((13929222893663264888638578089911816263328761495920147364667233350529 : Rat) / 72906806489410438842371736130294032164057314972938357184626143511873532801)
def q11EdgeS004G013082F01LogP4 : Rat := ((335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161 : Rat) / 304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401)
def q11EdgeS004G013082F01LogP5 : Rat := ((8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049 : Rat) / 1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001)
def q11EdgeS004G013082F01LogP6 : Rat := ((194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841 : Rat) / 5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601)
theorem q11EdgeS004G013082F01LogH6_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 6 0 = q11EdgeS004G013082F01LogH6 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082F01LogH5_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 5 1 = q11EdgeS004G013082F01LogH5 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4177559958243451509417601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH6)) = q11EdgeS004G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 5 0 q11EdgeS004G013082F01LogH6 q11EdgeS004G013082F01LogH5 q11EdgeS004G013082F01LogH6_exact hBridge32
theorem q11EdgeS004G013082F01LogH4_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 4 2 = q11EdgeS004G013082F01LogH4 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH4 = N3.frac (46169706191954184689091092) (413578435866101699432342499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45953159540677966603593611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (1 : Int) * (45953159540677966603593611 : Int) = (24060739030690898388609 : Int) * 4177559958243451509417601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH5) = N3.frac (24060739030690898388609) (45953159540677966603593611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45953159540677966603593611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (413578435866101699432342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45953159540677966603593611 + (24060739030690898388609 : Int) * 9) * (413578435866101699432342499 : Int) = (46169706191954184689091092 : Int) * 9 * 45953159540677966603593611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH5)) = N3.frac (46169706191954184689091092) (413578435866101699432342499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (413578435866101699432342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (413578435866101699432342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46169706191954184689091092 : Int) * 413578435866101699432342499 = (46169706191954184689091092 : Int) * 413578435866101699432342499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH5)) = q11EdgeS004G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 4 1 q11EdgeS004G013082F01LogH5 q11EdgeS004G013082F01LogH4 q11EdgeS004G013082F01LogH5_exact hBridge32
theorem q11EdgeS004G013082F01LogH3_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 3 3 = q11EdgeS004G013082F01LogH3 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH3 = N3.frac (192836094892204642963599645001434264421876884902455) (1343804554763365180561038680137900268666354061830477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH4 = N3.frac (46169706191954184689091092) (413578435866101699432342499) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (413578435866101699432342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191972079251909311508719811448271466952336294547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (46169706191954184689091092 : Int) * (191972079251909311508719811448271466952336294547211 : Int) = (123430805756475922125690507594685352791512907892 : Int) * 4177559958243451509417601 * 413578435866101699432342499 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH4) = N3.frac (123430805756475922125690507594685352791512907892) (191972079251909311508719811448271466952336294547211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191972079251909311508719811448271466952336294547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1343804554763365180561038680137900268666354061830477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191972079251909311508719811448271466952336294547211 + (123430805756475922125690507594685352791512907892 : Int) * 7) * (1343804554763365180561038680137900268666354061830477 : Int) = (192836094892204642963599645001434264421876884902455 : Int) * 7 * 191972079251909311508719811448271466952336294547211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH4)) = N3.frac (192836094892204642963599645001434264421876884902455) (1343804554763365180561038680137900268666354061830477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1343804554763365180561038680137900268666354061830477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1343804554763365180561038680137900268666354061830477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192836094892204642963599645001434264421876884902455 : Int) * 1343804554763365180561038680137900268666354061830477 = (192836094892204642963599645001434264421876884902455 : Int) * 1343804554763365180561038680137900268666354061830477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH4)) = q11EdgeS004G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 3 2 q11EdgeS004G013082F01LogH4 q11EdgeS004G013082F01LogH3 q11EdgeS004G013082F01LogH4_exact hBridge32
theorem q11EdgeS004G013082F01LogH2_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 2 4 = q11EdgeS004G013082F01LogH2 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH2 = N3.frac (5637022994459098201077264548288436341517055697542304656816538754012502701152) (28069120498423018954313118410163202383162066264581267516081065252071310128385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH3 = N3.frac (192836094892204642963599645001434264421876884902455) (1343804554763365180561038680137900268666354061830477) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1343804554763365180561038680137900268666354061830477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5613824099684603790862623682032640476632413252916253503216213050414262025677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (192836094892204642963599645001434264421876884902455 : Int) * (5613824099684603790862623682032640476632413252916253503216213050414262025677 : Int) = (4639778954898882042928173251159172976928488925210230720065140719648135095 : Int) * 4177559958243451509417601 * 1343804554763365180561038680137900268666354061830477 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH3) = N3.frac (4639778954898882042928173251159172976928488925210230720065140719648135095) (5613824099684603790862623682032640476632413252916253503216213050414262025677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5613824099684603790862623682032640476632413252916253503216213050414262025677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28069120498423018954313118410163202383162066264581267516081065252071310128385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5613824099684603790862623682032640476632413252916253503216213050414262025677 + (4639778954898882042928173251159172976928488925210230720065140719648135095 : Int) * 5) * (28069120498423018954313118410163202383162066264581267516081065252071310128385 : Int) = (5637022994459098201077264548288436341517055697542304656816538754012502701152 : Int) * 5 * 5613824099684603790862623682032640476632413252916253503216213050414262025677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH3)) = N3.frac (5637022994459098201077264548288436341517055697542304656816538754012502701152) (28069120498423018954313118410163202383162066264581267516081065252071310128385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28069120498423018954313118410163202383162066264581267516081065252071310128385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28069120498423018954313118410163202383162066264581267516081065252071310128385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5637022994459098201077264548288436341517055697542304656816538754012502701152 : Int) * 28069120498423018954313118410163202383162066264581267516081065252071310128385 = (5637022994459098201077264548288436341517055697542304656816538754012502701152 : Int) * 28069120498423018954313118410163202383162066264581267516081065252071310128385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH3)) = q11EdgeS004G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 2 3 q11EdgeS004G013082F01LogH3 q11EdgeS004G013082F01LogH2 q11EdgeS004G013082F01LogH3_exact hBridge32
theorem q11EdgeS004G013082F01LogH1_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 1 5 = q11EdgeS004G013082F01LogH1 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH1 = N3.frac (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089) (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH2 = N3.frac (5637022994459098201077264548288436341517055697542304656816538754012502701152) (28069120498423018954313118410163202383162066264581267516081065252071310128385) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28069120498423018954313118410163202383162066264581267516081065252071310128385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (5637022994459098201077264548288436341517055697542304656816538754012502701152 : Int) * (117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385 : Int) = (135630939179684107928686198045322472724327914369842413720338530317178896222476391111825176687977568 : Int) * 4177559958243451509417601 * 28069120498423018954313118410163202383162066264581267516081065252071310128385 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH2) = N3.frac (135630939179684107928686198045322472724327914369842413720338530317178896222476391111825176687977568) (117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385 + (135630939179684107928686198045322472724327914369842413720338530317178896222476391111825176687977568 : Int) * 3) * (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 : Int) = (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089 : Int) * 3 * 117260433857322475882379123738435496394738046569113101514147544143116300750868209964522543163888704385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH2)) = N3.frac (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089) (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089 : Int) * 351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 = (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089 : Int) * 351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH2)) = q11EdgeS004G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 1 4 q11EdgeS004G013082F01LogH2 q11EdgeS004G013082F01LogH1 q11EdgeS004G013082F01LogH2_exact hBridge32
theorem q11EdgeS004G013082F01LogH0_exact : hsum (q11EdgeS004G013082F01LogY ^ 2) 0 6 = q11EdgeS004G013082F01LogH0 := by
  have hBridge1 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt2 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge6 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge8 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F01LogH0 = N3.frac (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452) (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F01LogH1 = N3.frac (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089) (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155) := rfl
  have hInt19 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24060739030690898388609 : Int) * (117667326674861528206165182332571463812911030312222628755308559734067837439535639137858018693952637089 : Int) * (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) = (943720946520965685982371707027405128813465115078161558544749850416960382741327502709308171512542953100736386455918756173067 : Int) * 4177559958243451509417601 * 351781301571967427647137371215306489184214139707339304542442632429348902252604629893567629491666113155 := rfl
  have hBridge23 : ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH1) = N3.frac (943720946520965685982371707027405128813465115078161558544749850416960382741327502709308171512542953100736386455918756173067) (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 + (943720946520965685982371707027405128813465115078161558544749850416960382741327502709308171512542953100736386455918756173067 : Int) * 1) * (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) = (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452 : Int) * 1 * 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH1)) = N3.frac (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452) (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452 : Int) * 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 = (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452 : Int) * 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F01LogY ^ 2) * q11EdgeS004G013082F01LogH1)) = q11EdgeS004G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 0 5 q11EdgeS004G013082F01LogH1 q11EdgeS004G013082F01LogH0 q11EdgeS004G013082F01LogH1_exact hBridge32
theorem q11EdgeS004G013082F01LogP0_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F01LogP0 := by
  have hBridge1 : q11EdgeS004G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082F01LogP1_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F01LogP1 := by
  have hBridge1 : q11EdgeS004G013082F01LogP1 = N3.frac (24060739030690898388609) (4177559958243451509417601) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24060739030690898388609 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 1 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP0 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24060739030690898388609 : Int) * 4177559958243451509417601 = (24060739030690898388609 : Int) * 4177559958243451509417601 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP0 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 0 q11EdgeS004G013082F01LogP0 q11EdgeS004G013082F01LogP1 q11EdgeS004G013082F01LogP0_exact hBridge19
theorem q11EdgeS004G013082F01LogP2_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F01LogP2 := by
  have hBridge1 : q11EdgeS004G013082F01LogP2 = N3.frac (578919162703012392549614688001922512780954881) (17452007204719028318974528313479224268394208595201) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP1 = N3.frac (24060739030690898388609) (4177559958243451509417601) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17452007204719028318974528313479224268394208595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24060739030690898388609 : Int) * (24060739030690898388609 : Int) * (17452007204719028318974528313479224268394208595201 : Int) = (578919162703012392549614688001922512780954881 : Int) * 4177559958243451509417601 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP1 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (578919162703012392549614688001922512780954881) (17452007204719028318974528313479224268394208595201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17452007204719028318974528313479224268394208595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17452007204719028318974528313479224268394208595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578919162703012392549614688001922512780954881 : Int) * 17452007204719028318974528313479224268394208595201 = (578919162703012392549614688001922512780954881 : Int) * 17452007204719028318974528313479224268394208595201 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP1 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 1 q11EdgeS004G013082F01LogP1 q11EdgeS004G013082F01LogP2 q11EdgeS004G013082F01LogP1_exact hBridge19
theorem q11EdgeS004G013082F01LogP3_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F01LogP3 := by
  have hBridge1 : q11EdgeS004G013082F01LogP3 = N3.frac (13929222893663264888638578089911816263328761495920147364667233350529) (72906806489410438842371736130294032164057314972938357184626143511873532801) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP2 = N3.frac (578919162703012392549614688001922512780954881) (17452007204719028318974528313479224268394208595201) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (17452007204719028318974528313479224268394208595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72906806489410438842371736130294032164057314972938357184626143511873532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578919162703012392549614688001922512780954881 : Int) * (24060739030690898388609 : Int) * (72906806489410438842371736130294032164057314972938357184626143511873532801 : Int) = (13929222893663264888638578089911816263328761495920147364667233350529 : Int) * 17452007204719028318974528313479224268394208595201 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP2 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (13929222893663264888638578089911816263328761495920147364667233350529) (72906806489410438842371736130294032164057314972938357184626143511873532801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72906806489410438842371736130294032164057314972938357184626143511873532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72906806489410438842371736130294032164057314972938357184626143511873532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13929222893663264888638578089911816263328761495920147364667233350529 : Int) * 72906806489410438842371736130294032164057314972938357184626143511873532801 = (13929222893663264888638578089911816263328761495920147364667233350529 : Int) * 72906806489410438842371736130294032164057314972938357184626143511873532801 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP2 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 2 q11EdgeS004G013082F01LogP2 q11EdgeS004G013082F01LogP3 q11EdgeS004G013082F01LogP2_exact hBridge19
theorem q11EdgeS004G013082F01LogP4_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F01LogP4 := by
  have hBridge1 : q11EdgeS004G013082F01LogP4 = N3.frac (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161) (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP3 = N3.frac (13929222893663264888638578089911816263328761495920147364667233350529) (72906806489410438842371736130294032164057314972938357184626143511873532801) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (72906806489410438842371736130294032164057314972938357184626143511873532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13929222893663264888638578089911816263328761495920147364667233350529 : Int) * (24060739030690898388609 : Int) * (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 : Int) = (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161 : Int) * 72906806489410438842371736130294032164057314972938357184626143511873532801 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP3 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161) (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161 : Int) * 304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 = (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161 : Int) * 304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP3 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 3 q11EdgeS004G013082F01LogP3 q11EdgeS004G013082F01LogP4 q11EdgeS004G013082F01LogP3_exact hBridge19
theorem q11EdgeS004G013082F01LogP5_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F01LogP5 := by
  have hBridge1 : q11EdgeS004G013082F01LogP5 = N3.frac (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049) (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP4 = N3.frac (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161) (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (335147396944756934835102381280262408259376176421689396396335458581177190870252670157724161 : Int) * (24060739030690898388609 : Int) * (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 : Int) = (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049 : Int) * 304572555473564872421763957762170120505813107971722341595188426345756625326930415492266345880230401 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP4 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049) (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049 : Int) * 1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 = (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049 : Int) * 1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP4 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 4 q11EdgeS004G013082F01LogP4 q11EdgeS004G013082F01LogP5 q11EdgeS004G013082F01LogP4_exact hBridge19
theorem q11EdgeS004G013082F01LogP6_exact : (q11EdgeS004G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F01LogP6 := by
  have hBridge1 : q11EdgeS004G013082F01LogP6 = N3.frac (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841) (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601) := rfl
  have hBridge2 : q11EdgeS004G013082F01LogP5 = N3.frac (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049) (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001) := rfl
  have hBridge3 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hInt4 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge8 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge10 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge9.trans hBridge8
  have hInt11 : (1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8063894054703168732345747935384701349404238755764588491215758820904808479563992469416232772751355034709606482049 : Int) * (24060739030690898388609 : Int) * (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 : Int) = (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841 : Int) * 1272370112126246986901754979213632266856333175571489899443100808459526452284695251025797885702969475206327100697055204688001 * 4177559958243451509417601 := rfl
  have hBridge15 : (q11EdgeS004G013082F01LogP5 * (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841) (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841 : Int) * 5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 = (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841 : Int) * 5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 := rfl
  have hBridge19 : (q11EdgeS004G013082F01LogP5 * (q11EdgeS004G013082F01LogY ^ 2)) = q11EdgeS004G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01LogY ^ 2) 5 q11EdgeS004G013082F01LogP5 q11EdgeS004G013082F01LogP6 q11EdgeS004G013082F01LogP5_exact hBridge19
def q11EdgeS004G013082F01LogPositive : QI := ⟨((1440642428915 : Rat) / 549755813888), ((360160607229 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082F01LogPositive_exact : logPos q11EdgeS004G013082F01LogArgument q11EdgeS004G013082F01LogK = q11EdgeS004G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082F01LogArgument q11EdgeS004G013082F01LogK q11EdgeS004G013082F01LogDown q11EdgeS004G013082F01LogUp q11EdgeS004G013082F01LogY q11EdgeS004G013082F01LogH0 q11EdgeS004G013082F01LogP6 q11EdgeS004G013082F01LogPositive
    q11EdgeS004G013082F01LogDown_exact q11EdgeS004G013082F01LogUp_exact q11EdgeS004G013082F01LogY_exact q11EdgeS004G013082F01LogH0_exact q11EdgeS004G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01LogDown = N3.frac (944396383423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F01LogUp = N3.frac (14756193491) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G013082F01LogY = N3.frac (-155115244353) (2043908011199) := rfl
  have hBridge7 : q11EdgeS004G013082F01LogH0 = N3.frac (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452) (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385) := rfl
  have hBridge8 : q11EdgeS004G013082F01LogP6 = N3.frac (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841) (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (944396383423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944396383422 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2043908011199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043908011198 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155115244353 : Int) * 1 < (0 : Int) * 2043908011199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155115244352 rfl
  have hBridge16 : q11EdgeS004G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082F01LogY) = N3.frac (155115244353) (2043908011199) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155115244353) (2043908011199))
  have hInt18 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155115244353 : Int) * (490806214115126055643158038704275827868501737710101772844138561107334644512348999147641494167155790907536670154822172561053452 : Int) * (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) = (-76131525832438615794485533746209976545734014196907551171217052689954035644075405528801399091380394733641526220373203638070138018074156556 : Int) * 2043908011199 * 489862493168605089957175666997248422739688272595023611285593811256917684129607671644932185995643247954435933768366253804880385 := rfl
  have hBridge22 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0) = N3.frac (-76131525832438615794485533746209976545734014196907551171217052689954035644075405528801399091380394733641526220373203638070138018074156556) (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76131525832438615794485533746209976545734014196907551171217052689954035644075405528801399091380394733641526220373203638070138018074156556 : Int) * (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) = (-152263051664877231588971067492419953091468028393815102342434105379908071288150811057602798182760789467283052440746407276140276036148313112 : Int) * 1 * 1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) = N3.frac (-152263051664877231588971067492419953091468028393815102342434105379908071288150811057602798182760789467283052440746407276140276036148313112) (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10864193614501394400788672052354187238906152010310990263171333646449357267323202840771745361990467358259250432941643316594382467548625459366619125048888827825599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155115244353 : Int) * (194023250421352818391335075378436512287714413493077768240995881711536059619630620993419754894921934506625600675479495055170155384579841 : Int) * (10864193614501394400788672052354187238906152010310990263171333646449357267323202840771745361990467358259250432941643316594382467548625459366619125048888827825599 : Int) = (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 2043908011199 * 5315402432484340077633899139751960838170770202786297016386057180627456275662270517865763934781691276045247551509615886448017305679746668176422905601 := rfl
  have hBridge32 : ((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) = N3.frac (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873) (10864193614501394400788672052354187238906152010310990263171333646449357267323202840771745361990467358259250432941643316594382467548625459366619125048888827825599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2043908011199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155115244353 : Int) * (-155115244353 : Int) * (4177559958243451509417601 : Int) = (24060739030690898388609 : Int) * 2043908011199 * 2043908011199 := rfl
  have hBridge37 : (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) = N3.frac (24060739030690898388609) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082F01LogY ^ 2) = (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogY) := pow_two q11EdgeS004G013082F01LogY
  have hBridge39 : (q11EdgeS004G013082F01LogY ^ 2) = N3.frac (24060739030690898388609) (4177559958243451509417601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4177559958243451509417601 - (24060739030690898388609 : Int) * 1) * (4177559958243451509417601 : Int) = (4153499219212760611028992 : Int) * 1 * 4177559958243451509417601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2)) = N3.frac (4153499219212760611028992) (4177559958243451509417601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10864193614501394400788672052354187238906152010310990263171333646449357267323202840771745361990467358259250432941643316594382467548625459366619125048888827825599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4177559958243451509417601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10801621076955499254740683964843517064170743205902700688026480214554610339043199423429932278916035827724263956437749220310318620198857966335330120930491690385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4153499219212760611028992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 4177559958243451509417601 * (10801621076955499254740683964843517064170743205902700688026480214554610339043199423429932278916035827724263956437749220310318620198857966335330120930491690385408 : Int) = (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 10864193614501394400788672052354187238906152010310990263171333646449357267323202840771745361990467358259250432941643316594382467548625459366619125048888827825599 * (4153499219212760611028992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))) = N3.frac (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873) (10801621076955499254740683964843517064170743205902700688026480214554610339043199423429932278916035827724263956437749220310318620198857966335330120930491690385408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10801621076955499254740683964843517064170743205902700688026480214554610339043199423429932278916035827724263956437749220310318620198857966335330120930491690385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * (5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 : Int) = (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 1 * 10801621076955499254740683964843517064170743205902700688026480214554610339043199423429932278916035827724263956437749220310318620198857966335330120930491690385408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2)))) = N3.frac (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873) (5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G013082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((14756193491 : Int) * 1099511627776 - (944396383423 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (944396383423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (944396383423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (944396383423 : Int) = (1 : Int) * 1099511627776 * (944396383423 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) / q11EdgeS004G013082F01LogDown) = N3.frac (1) (944396383423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-152263051664877231588971067492419953091468028393815102342434105379908071288150811057602798182760789467283052440746407276140276036148313112 : Int) * 5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 - (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615) * (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) = (-316212233102521492468617077144308269643782185840743567223574419717248058243040842184023847209233610326720704887424471033619446532973908137823807548663328524702657 : Int) * 1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 * 5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) = N3.frac (-316212233102521492468617077144308269643782185840743567223574419717248058243040842184023847209233610326720704887424471033619446532973908137823807548663328524702657) (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-316212233102521492468617077144308269643782185840743567223574419717248058243040842184023847209233610326720704887424471033619446532973908137823807548663328524702657 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) * (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Int) = (519644253446892591197490469292158377628952224861322195378248046784652133133391539077753768135608758178006768193673073894306938790389813632300088071541453093791136715090596946447 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogK : Rat) * L2.lo)) = N3.frac (519644253446892591197490469292158377628952224861322195378248046784652133133391539077753768135608758178006768193673073894306938790389813632300088071541453093791136715090596946447) (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-152263051664877231588971067492419953091468028393815102342434105379908071288150811057602798182760789467283052440746407276140276036148313112 : Int) * 5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 + (30095963899271452633597172595225853550605908288858838294733979183751599746869780010995436885623183709854692546262403730923773868472080724952887873 : Int) * 1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615) * (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) = (-316212233102498318576414638125780399820883861933509600674191998411761113079069353452218757478625143840318775035967882920358824482101096831945084046505114801040447 : Int) * 1001233874173227353199399405611422323927215864124918484087184898365869202200199301503926369165578750605263974358361955353759134305435431615 * 5400810538477749627370341982421758532085371602951350344013240107277305169521599711714966139458017913862131978218874610155159310099428983167665060465245845192704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) = N3.frac (-316212233102498318576414638125780399820883861933509600674191998411761113079069353452218757478625143840318775035967882920358824482101096831945084046505114801040447) (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (944396383423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-316212233102498318576414638125780399820883861933509600674191998411761113079069353452218757478625143840318775035967882920358824482101096831945084046505114801040447 : Int) * 944396383423 + (1 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) * (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) = (-316212233100296582002861286179149200376945098277670004938768559283277091036861869514394262249368743266285785062073662644996957124725092944583488217346167235963967 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 * 944396383423 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) / q11EdgeS004G013082F01LogDown)) = N3.frac (-316212233100296582002861286179149200376945098277670004938768559283277091036861869514394262249368743266285785062073662644996957124725092944583488217346167235963967) (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-316212233100296582002861286179149200376945098277670004938768559283277091036861869514394262249368743266285785062073662644996957124725092944583488217346167235963967 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040) * (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Int) = (519644253447104775195033140418945067739443730886255349524844700980677604509425261233786009472519781376752111180744698266404924311201455525007842651931456481510948554491506236913 : Int) * 2079312057313933606537581663232377034852868067136269882445097441301762490265815889010261963691336896836920811614266724909736334388280158519551048279119650399191040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) / q11EdgeS004G013082F01LogDown)) + ((q11EdgeS004G013082F01LogK : Rat) * L2.hi)) = N3.frac (519644253447104775195033140418945067739443730886255349524844700980677604509425261233786009472519781376752111180744698266404924311201455525007842651931456481510948554491506236913) (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2881284857830 : Int) * 198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 ≤ (519644253446892591197490469292158377628952224861322195378248046784652133133391539077753768135608758178006768193673073894306938790389813632300088071541453093791136715090596946447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90535975287155472880288991011078481493051797774926392393068436368815222509324328755381793326492298860101028696100952305565303969217530351489319027411488250619791899476069711872 rfl
  have hInt115 : (519644253446892591197490469292158377628952224861322195378248046784652133133391539077753768135608758178006768193673073894306938790389813632300088071541453093791136715090596946447 : Int) * 1099511627776 < ((2881284857830 : Int)+1) * 198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107762675198258422396503693852238725352505230722413798727565398594197710293430635025046326684964848436510834594139023138249577774049544092285004271912514053380208100523930288127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogK : Rat) * L2.lo))) = N3.frac (2881284857830) 1099511627776 := root129_rdn_cert (2881284857830 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2881284857832 : Int)-1) * 198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 < (519644253447104775195033140418945067739443730886255349524844700980677604509425261233786009472519781376752111180744698266404924311201455525007842651931456481510948554491506236913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125536097327902692235766025865558359543458326591997586859781223626334732153695294859667222245225580178037002271750953019837924368247238850247469478052250490750258514268927295487 rfl
  have hInt119 : (519644253447104775195033140418945067739443730886255349524844700980677604509425261233786009472519781376752111180744698266404924311201455525007842651931456481510948554491506236913 : Int) * 1099511627776 ≤ (2881284857832 : Int) * 198298650485413895276792684863317206845557028497340191120633834963012932802754963780428120011457147296611863290239975443814881743267074443774323299324002304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72762553157511203041026658997758847302098701905342604260852611336678200649059668920760897766231567118574861018489022423976957375019835593526853821271751813249741485731072704512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) / q11EdgeS004G013082F01LogDown)) + ((q11EdgeS004G013082F01LogK : Rat) * L2.hi))) = N3.frac (2881284857832) 1099511627776 := root129_rup_cert (2881284857832 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082F01LogPositive.lo = N3.frac (1440642428915) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G013082F01LogPositive.hi = N3.frac (360160607229) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2881284857830 : Int) * 549755813888 = (1440642428915 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogK : Rat) * L2.lo))) = q11EdgeS004G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2881284857832 : Int) * 137438953472 = (360160607229 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082F01LogY * q11EdgeS004G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F01LogY) * q11EdgeS004G013082F01LogP6) / ((1 : Rat) - (q11EdgeS004G013082F01LogY ^ 2))))) + ((q11EdgeS004G013082F01LogUp - q11EdgeS004G013082F01LogDown) / q11EdgeS004G013082F01LogDown)) + ((q11EdgeS004G013082F01LogK : Rat) * L2.hi))) = q11EdgeS004G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082F01LogValue : QI := ⟨((1440642428915 : Rat) / 549755813888), ((360160607229 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082F01LogValue_exact : logI q11EdgeS004G013082F01LogArgument = q11EdgeS004G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082F01LogArgument q11EdgeS004G013082F01LogK q11EdgeS004G013082F01LogPositive q11EdgeS004G013082F01LogValue q11EdgeS004G013082F01LogK_exact q11EdgeS004G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01LogArgument = N3.frac (427904451002553477195875426690423362162653401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (427904451002553477195875426690423362162653401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427904451002553477195875426690423362162653400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F01LogPositive.lo = N3.frac (1440642428915) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G013082F01LogPositive.hi = N3.frac (360160607229) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G013082F01LogValue.lo = N3.frac (1440642428915) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G013082F01LogValue.hi = N3.frac (360160607229) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1440642428915 : Int) * 549755813888 = (1440642428915 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G013082F01LogPositive.lo = q11EdgeS004G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (360160607229 : Int) * 137438953472 = (360160607229 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G013082F01LogPositive.hi = q11EdgeS004G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082F01AtanMagnitude : Rat := ((20314918119720220024549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082F01AtanReduced : Rat := ((3899814456050000000000 : Rat) / 20314918119720220024549)
def q11EdgeS004G013082F01AtanRatio : Rat := ((-4715660295520220024549 : Rat) / 85159486934930880098196)
def q11EdgeS004G013082F01AtanDown : Rat := ((-15221214671 : Rat) / 274877906944)
def q11EdgeS004G013082F01AtanUp : Rat := ((-60884858683 : Rat) / 1099511627776)
def q11EdgeS004G013082F01AtanIndex : Nat := 1
theorem q11EdgeS004G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082F01AtanArgument = q11EdgeS004G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082F01AtanArgument = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (20314918119720220024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20314918119720220024549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082F01AtanMagnitude = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20314918119720220024549 : Int) * 3899814456050000000000 = (20314918119720220024549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082F01AtanArgument = q11EdgeS004G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082F01AtanMagnitude = q11EdgeS004G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G013082F01AtanMagnitude = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (20314918119720220024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16415103663670220024548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (20314918119720220024549 : Int) = (3899814456050000000000 : Int) * 1 * (20314918119720220024549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082F01AtanMagnitude) = N3.frac (3899814456050000000000) (20314918119720220024549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082F01AtanReduced = N3.frac (3899814456050000000000) (20314918119720220024549) := rfl
  have hInt14 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 20314918119720220024549 = (3899814456050000000000 : Int) * 20314918119720220024549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082F01AtanMagnitude) = q11EdgeS004G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082F01AtanIndex_exact : atIdx q11EdgeS004G013082F01AtanReduced = q11EdgeS004G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G013082F01AtanReduced = N3.frac (3899814456050000000000) (20314918119720220024549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20314918119720220024549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20314918119720220024548 rfl
  have hInt12 : (1 : Int) * 20314918119720220024549 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10883597528679779975451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20314918119720220024549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20314918119720220024548 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3899814456050000000000 : Int) * 8 < (3 : Int) * 20314918119720220024549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29746238710760660073646 rfl
  have hBridge25 : q11EdgeS004G013082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082F01AtanIndex]
theorem q11EdgeS004G013082F01AtanRatio_exact : (q11EdgeS004G013082F01AtanReduced - (q11EdgeS004G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082F01AtanReduced * ((q11EdgeS004G013082F01AtanIndex : Rat) / 4)) = q11EdgeS004G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G013082F01AtanReduced = N3.frac (3899814456050000000000) (20314918119720220024549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81259672478880880098196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (1 : Int) * 20314918119720220024549) * (81259672478880880098196 : Int) = (-4715660295520220024549 : Int) * 20314918119720220024549 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082F01AtanReduced - ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4715660295520220024549) (81259672478880880098196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (20314918119720220024549 : Int) = (974953614012500000000 : Int) * 20314918119720220024549 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082F01AtanReduced * ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (20314918119720220024549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20314918119720220024549 + (974953614012500000000 : Int) * 1) * (20314918119720220024549 : Int) = (21289871733732720024549 : Int) * 1 * 20314918119720220024549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082F01AtanReduced * ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21289871733732720024549) (20314918119720220024549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81259672478880880098196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20314918119720220024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85159486934930880098196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21289871733732720024549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4715660295520220024549 : Int) * 20314918119720220024549 * (85159486934930880098196 : Int) = (-4715660295520220024549 : Int) * 81259672478880880098196 * (21289871733732720024549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F01AtanReduced - ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F01AtanReduced * ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4715660295520220024549) (85159486934930880098196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082F01AtanRatio = N3.frac (-4715660295520220024549) (85159486934930880098196) := rfl
  have hInt35 : (85159486934930880098196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (85159486934930880098196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4715660295520220024549 : Int) * 85159486934930880098196 = (-4715660295520220024549 : Int) * 85159486934930880098196 := rfl
  have hBridge38 : ((q11EdgeS004G013082F01AtanReduced - ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F01AtanReduced * ((q11EdgeS004G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082F01AtanDown_exact : rdn q11EdgeS004G013082F01AtanRatio = q11EdgeS004G013082F01AtanDown := by
  have hBridge1 : q11EdgeS004G013082F01AtanRatio = N3.frac (-4715660295520220024549) (85159486934930880098196) := rfl
  have hInt2 : 0 < (85159486934930880098196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-60884858684 : Int) * 85159486934930880098196 ≤ (-4715660295520220024549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69120618172869833061040 rfl
  have hInt4 : (-4715660295520220024549 : Int) * 1099511627776 < ((-60884858684 : Int)+1) * 85159486934930880098196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16038868762061047037155 rfl
  have hBridge5 : (rdn q11EdgeS004G013082F01AtanRatio) = N3.frac (-60884858684) 1099511627776 := root129_rdn_cert (-60884858684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60884858684 : Int) * 274877906944 = (-15221214671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082F01AtanRatio) = q11EdgeS004G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082F01AtanUp_exact : rup q11EdgeS004G013082F01AtanRatio = q11EdgeS004G013082F01AtanUp := by
  have hBridge1 : q11EdgeS004G013082F01AtanRatio = N3.frac (-4715660295520220024549) (85159486934930880098196) := rfl
  have hInt2 : 0 < (85159486934930880098196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-60884858683 : Int)-1) * 85159486934930880098196 < (-4715660295520220024549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69120618172869833061039 rfl
  have hInt4 : (-4715660295520220024549 : Int) * 1099511627776 ≤ (-60884858683 : Int) * 85159486934930880098196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16038868762061047037156 rfl
  have hBridge5 : (rup q11EdgeS004G013082F01AtanRatio) = N3.frac (-60884858683) 1099511627776 := root129_rup_cert (-60884858683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F01AtanUp = N3.frac (-60884858683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60884858683 : Int) * 1099511627776 = (-60884858683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082F01AtanRatio) = q11EdgeS004G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082F01AtanH0 : Rat := ((8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G013082F01AtanH1 : Rat := ((37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G013082F01AtanH2 : Rat := ((298278714823804958105043974953050298980814712822493361867762889927973733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G013082F01AtanH3 : Rat := ((563845532823190094340361493881453069277062787455 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G013082F01AtanH4 : Rat := ((829051332600511566866327 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F01AtanP1 : Rat := ((231685376060665638241 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G013082F01AtanP2 : Rat := ((53678113480372058415972446895187881574081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G013082F01AtanP3 : Rat := ((12436433907927085987858137514499540892701480006756347588031521 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G013082F01AtanP4 : Rat := ((2881339866811700498147654525451233472435578091079041114614950861342869154290994561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G013082F01AtanP5 : Rat := ((667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G013082F01AtanP6 : Rat := ((154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G013082F01AtanH6_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 6 0 = q11EdgeS004G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082F01AtanH5_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 5 1 = q11EdgeS004G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-231685376060665638241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH6)) = q11EdgeS004G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 5 0 q11EdgeS004G013082F01AtanH6 q11EdgeS004G013082F01AtanH5 q11EdgeS004G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e499e93ffc67ac5 : q11EdgeS004G013082F01AtanH4 = N3.frac (829051332600511566866327) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanH4_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 4 2 = q11EdgeS004G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH4 = N3.frac (829051332600511566866327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6e499e93ffc67ac5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-231685376060665638241 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-231685376060665638241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH5) = N3.frac (-231685376060665638241) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-231685376060665638241 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829051332600511566866327 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH5)) = N3.frac (829051332600511566866327) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829051332600511566866327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829051332600511566866327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH5)) = q11EdgeS004G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 4 1 q11EdgeS004G013082F01AtanH5 q11EdgeS004G013082F01AtanH4 q11EdgeS004G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd6578ad9d19b684 : q11EdgeS004G013082F01AtanH3 = N3.frac (563845532823190094340361493881453069277062787455) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanH3_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 3 3 = q11EdgeS004G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH3 = N3.frac (563845532823190094340361493881453069277062787455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd6578ad9d19b684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH4 = N3.frac (829051332600511566866327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6e499e93ffc67ac5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-231685376060665638241 : Int) * (829051332600511566866327 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-192079069767145508388535717221000675786410807 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH4) = N3.frac (-192079069767145508388535717221000675786410807) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-192079069767145508388535717221000675786410807 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563845532823190094340361493881453069277062787455 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH4)) = N3.frac (563845532823190094340361493881453069277062787455) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563845532823190094340361493881453069277062787455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563845532823190094340361493881453069277062787455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH4)) = q11EdgeS004G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 3 2 q11EdgeS004G013082F01AtanH4 q11EdgeS004G013082F01AtanH3 q11EdgeS004G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9bd3774f99617def : q11EdgeS004G013082F01AtanH2 = N3.frac (298278714823804958105043974953050298980814712822493361867762889927973733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanH2_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 2 4 = q11EdgeS004G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH2 = N3.frac (298278714823804958105043974953050298980814712822493361867762889927973733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9bd3774f99617def
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH3 = N3.frac (563845532823190094340361493881453069277062787455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cd6578ad9d19b684
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-231685376060665638241 : Int) * (563845532823190094340361493881453069277062787455 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-130634764312267187644777666364673185694788906927301160542788103066655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH3) = N3.frac (-130634764312267187644777666364673185694788906927301160542788103066655) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-130634764312267187644777666364673185694788906927301160542788103066655 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298278714823804958105043974953050298980814712822493361867762889927973733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH3)) = N3.frac (298278714823804958105043974953050298980814712822493361867762889927973733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298278714823804958105043974953050298980814712822493361867762889927973733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298278714823804958105043974953050298980814712822493361867762889927973733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH3)) = q11EdgeS004G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 2 3 q11EdgeS004G013082F01AtanH3 q11EdgeS004G013082F01AtanH2 q11EdgeS004G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65c4ed03e3c5ded3 : q11EdgeS004G013082F01AtanH1 = N3.frac (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanH1_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 1 5 = q11EdgeS004G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH1 = N3.frac (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65c4ed03e3c5ded3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH2 = N3.frac (298278714823804958105043974953050298980814712822493361867762889927973733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9bd3774f99617def
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-231685376060665638241 : Int) * (298278714823804958105043974953050298980814712822493361867762889927973733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-69106816214845294077722716477074799528180887924058392169376393770502814808563765032328323653 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH2) = N3.frac (-69106816214845294077722716477074799528180887924058392169376393770502814808563765032328323653) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-69106816214845294077722716477074799528180887924058392169376393770502814808563765032328323653 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH2)) = N3.frac (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH2)) = q11EdgeS004G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 1 4 q11EdgeS004G013082F01AtanH2 q11EdgeS004G013082F01AtanH1 q11EdgeS004G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b8080cca6ae5f40 : q11EdgeS004G013082F01AtanH0 = N3.frac (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanH0_exact : hsum (-q11EdgeS004G013082F01AtanDown ^ 2) 0 6 = q11EdgeS004G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge8 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (-231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F01AtanH0 = N3.frac (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2b8080cca6ae5f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F01AtanH1 = N3.frac (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65c4ed03e3c5ded3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-231685376060665638241 : Int) * (37575318026446457580163153605328233616702955027022443519586499110298463604817898565236855184827 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8705651687556356118511077250710357543280221526401221512099197348840254365437585191204748741594684985075219974169307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH1) = N3.frac (-8705651687556356118511077250710357543280221526401221512099197348840254365437585191204748741594684985075219974169307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8705651687556356118511077250710357543280221526401221512099197348840254365437585191204748741594684985075219974169307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH1)) = N3.frac (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F01AtanDown ^ 2)) * q11EdgeS004G013082F01AtanH1)) = q11EdgeS004G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F01AtanDown ^ 2) 0 5 q11EdgeS004G013082F01AtanH1 q11EdgeS004G013082F01AtanH0 q11EdgeS004G013082F01AtanH1_exact hBridge33
theorem q11EdgeS004G013082F01AtanP0_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_73268db0e188c36b : q11EdgeS004G013082F01AtanP1 = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP1_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP1 = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_73268db0e188c36b
  have hBridge2 : q11EdgeS004G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP0 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231685376060665638241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (231685376060665638241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP0 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 0 q11EdgeS004G013082F01AtanP0 q11EdgeS004G013082F01AtanP1 q11EdgeS004G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a93fd481101fee98 : q11EdgeS004G013082F01AtanP2 = N3.frac (53678113480372058415972446895187881574081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP2_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP2 = N3.frac (53678113480372058415972446895187881574081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a93fd481101fee98
  have hBridge2 : q11EdgeS004G013082F01AtanP1 = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_73268db0e188c36b
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231685376060665638241 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (53678113480372058415972446895187881574081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP1 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (53678113480372058415972446895187881574081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53678113480372058415972446895187881574081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (53678113480372058415972446895187881574081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP1 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 1 q11EdgeS004G013082F01AtanP1 q11EdgeS004G013082F01AtanP2 q11EdgeS004G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_368abd7df52fd986 : q11EdgeS004G013082F01AtanP3 = N3.frac (12436433907927085987858137514499540892701480006756347588031521) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP3_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP3 = N3.frac (12436433907927085987858137514499540892701480006756347588031521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_368abd7df52fd986
  have hBridge2 : q11EdgeS004G013082F01AtanP2 = N3.frac (53678113480372058415972446895187881574081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a93fd481101fee98
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53678113480372058415972446895187881574081 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12436433907927085987858137514499540892701480006756347588031521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP2 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (12436433907927085987858137514499540892701480006756347588031521) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12436433907927085987858137514499540892701480006756347588031521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12436433907927085987858137514499540892701480006756347588031521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP2 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 2 q11EdgeS004G013082F01AtanP2 q11EdgeS004G013082F01AtanP3 q11EdgeS004G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1cf4775fafbad2c7 : q11EdgeS004G013082F01AtanP4 = N3.frac (2881339866811700498147654525451233472435578091079041114614950861342869154290994561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP4_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP4 = N3.frac (2881339866811700498147654525451233472435578091079041114614950861342869154290994561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1cf4775fafbad2c7
  have hBridge2 : q11EdgeS004G013082F01AtanP3 = N3.frac (12436433907927085987858137514499540892701480006756347588031521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_368abd7df52fd986
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12436433907927085987858137514499540892701480006756347588031521 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2881339866811700498147654525451233472435578091079041114614950861342869154290994561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP3 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (2881339866811700498147654525451233472435578091079041114614950861342869154290994561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2881339866811700498147654525451233472435578091079041114614950861342869154290994561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2881339866811700498147654525451233472435578091079041114614950861342869154290994561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP3 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 3 q11EdgeS004G013082F01AtanP3 q11EdgeS004G013082F01AtanP4 q11EdgeS004G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffed48a9073b7169 : q11EdgeS004G013082F01AtanP5 = N3.frac (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP5_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP5 = N3.frac (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffed48a9073b7169
  have hBridge2 : q11EdgeS004G013082F01AtanP4 = N3.frac (2881339866811700498147654525451233472435578091079041114614950861342869154290994561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1cf4775fafbad2c7
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2881339866811700498147654525451233472435578091079041114614950861342869154290994561 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP4 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP4 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 4 q11EdgeS004G013082F01AtanP4 q11EdgeS004G013082F01AtanP5 q11EdgeS004G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4cc5ef14bea1aa4 : q11EdgeS004G013082F01AtanP6 = N3.frac (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanP6_exact : (q11EdgeS004G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G013082F01AtanP6 = N3.frac (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d4cc5ef14bea1aa4
  have hBridge2 : q11EdgeS004G013082F01AtanP5 = N3.frac (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffed48a9073b7169
  have hBridge3 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15221214671 : Int) * (-15221214671 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (231685376060665638241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F01AtanDown ^ 2) = (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanDown) := pow_two q11EdgeS004G013082F01AtanDown
  have hBridge10 : (q11EdgeS004G013082F01AtanDown ^ 2) = N3.frac (231685376060665638241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (667564310600857073122096386733935696768693602935016912010130443128142531894928939858455024881724607201 : Int) * (231685376060665638241 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F01AtanP5 * (q11EdgeS004G013082F01AtanDown ^ 2)) = N3.frac (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F01AtanP5 * (q11EdgeS004G013082F01AtanDown ^ 2)) = q11EdgeS004G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F01AtanDown ^ 2) 5 q11EdgeS004G013082F01AtanP5 q11EdgeS004G013082F01AtanP6 q11EdgeS004G013082F01AtanP5_exact hBridge19
def q11EdgeS004G013082F01AtanSeries : QI := ⟨((-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803 : Rat) / (3465 * 2 ^ 494)), ((-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS004G013082F01AtanShifted : QI := ⟨((3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957 : Rat) / (330448150634765625 * 2 ^ 494)), ((3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G013082F01AtanPositive : QI := ⟨((23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Rat) / (330448150634765625 * 2 ^ 494)), ((23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G013082F01AtanValue : QI := ⟨((1518574679407 : Rat) / 1099511627776), ((1518574679409 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_490223605fea61d8 : q11EdgeS004G013082F01AtanSeries.lo = N3.frac (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba880464dcbd22bf : q11EdgeS004G013082F01AtanSeries.hi = N3.frac (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanSeries_exact : atser q11EdgeS004G013082F01AtanRatio = q11EdgeS004G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082F01AtanRatio q11EdgeS004G013082F01AtanDown q11EdgeS004G013082F01AtanUp q11EdgeS004G013082F01AtanH0 q11EdgeS004G013082F01AtanP6 q11EdgeS004G013082F01AtanSeries
    q11EdgeS004G013082F01AtanDown_exact q11EdgeS004G013082F01AtanUp_exact q11EdgeS004G013082F01AtanH0_exact q11EdgeS004G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01AtanDown = N3.frac (-15221214671) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G013082F01AtanUp = N3.frac (-60884858683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082F01AtanH0 = N3.frac (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2b8080cca6ae5f40
  have hBridge7 : q11EdgeS004G013082F01AtanP6 = N3.frac (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d4cc5ef14bea1aa4
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15221214671 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15221214670 rfl
  have hBridge11 : q11EdgeS004G013082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-15221214671 : Int) * (8524291315219123048290668544436641007119300814233772072515453093008123866774427087843197287081919858477110154176650533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-129750068027091201322396165520977215527524517000877337093842290493507582523132159037098680293678717328698032796436705018539569643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) = N3.frac (-129750068027091201322396165520977215527524517000877337093842290493507582523132159037098680293678717328698032796436705018539569643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082F01AtanDown) = N3.frac (15221214671) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15221214671) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15221214671 : Int) * (154664888346238571878066551811264487686810936923119935595252619340413820273701523170611102506666399432459351408643689573441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2354187467584343477936514621544000643039785486297448762775034287455485184361222859959552149509955474344096353272391843946829881152911 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) = N3.frac (2354187467584343477936514621544000643039785486297448762775034287455485184361222859959552149509955474344096353272391843946829881152911) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2354187467584343477936514621544000643039785486297448762775034287455485184361222859959552149509955474344096353272391843946829881152911 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (181091343660334113687424201657230818695368114330572981751925714419652706489324835381504011500765805718776642559414757226679221627147 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat)) = N3.frac (181091343660334113687424201657230818695368114330572981751925714419652706489324835381504011500765805718776642559414757226679221627147) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-129750068027091201322396165520977215527524517000877337093842290493507582523132159037098680293678717328698032796436705018539569643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (181091343660334113687424201657230818695368114330572981751925714419652706489324835381504011500765805718776642559414757226679221627147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) - (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat))) = N3.frac (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-129750068027091201322396165520977215527524517000877337093842290493507582523132159037098680293678717328698032796436705018539569643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (181091343660334113687424201657230818695368114330572981751925714419652706489324835381504011500765805718776642559414757226679221627147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-9803637958419069496014302102908431139445268382277027768429216293478303871849988470255593192959362692778711812990678445539485004843768059316794812824093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) + (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat))) = N3.frac (-9803637958419069496014302102908431139445268382277027768429216293478303871849988470255593192959362692778711812990678445539485004843768059316794812824093) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60884858683 : Int) * 274877906944 - (-15221214671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G013082F01AtanUp - q11EdgeS004G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-9803637958419069496014302102908431139445268382277027768429216293478303871849988470255593192959362692778711812990678445539485004843768059316794812824093 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) + (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F01AtanUp - q11EdgeS004G013082F01AtanDown)) = N3.frac (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082F01AtanSeries.lo = N3.frac (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_490223605fea61d8
  have hBridge53 : q11EdgeS004G013082F01AtanSeries.hi = N3.frac (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba880464dcbd22bf
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) - (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat))) = q11EdgeS004G013082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082F01AtanDown * q11EdgeS004G013082F01AtanH0) + (((-q11EdgeS004G013082F01AtanDown) * q11EdgeS004G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F01AtanUp - q11EdgeS004G013082F01AtanDown)) = q11EdgeS004G013082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0bab2a006d4d3693 : q11EdgeS004G013082F01AtanShifted.lo = N3.frac (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8125dc54af61c24 : q11EdgeS004G013082F01AtanShifted.hi = N3.frac (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanShifted_exact : atanS q11EdgeS004G013082F01AtanReduced = q11EdgeS004G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082F01AtanReduced q11EdgeS004G013082F01AtanRatio q11EdgeS004G013082F01AtanIndex q11EdgeS004G013082F01AtanSeries q11EdgeS004G013082F01AtanShifted
    q11EdgeS004G013082F01AtanIndex_exact q11EdgeS004G013082F01AtanRatio_exact q11EdgeS004G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082F01AtanSeries.lo = N3.frac (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_490223605fea61d8
  have hBridge9 : q11EdgeS004G013082F01AtanSeries.hi = N3.frac (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba880464dcbd22bf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-9803637958419070750977313669023838993294985866886601327330248604349067412695189398448849163980471886601511513297712076661617941588035640203800688952803 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082F01AtanSeries.lo) = N3.frac (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-9803637958257885740514508318860213091808024496738764260283196640430280605279689901723566069482546565372427604691923748748079417225227426059633226709533 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082F01AtanSeries.hi) = N3.frac (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082F01AtanShifted.lo = N3.frac (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bab2a006d4d3693
  have hBridge21 : q11EdgeS004G013082F01AtanShifted.hi = N3.frac (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8125dc54af61c24
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082F01AtanSeries.lo) = q11EdgeS004G013082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082F01AtanSeries.hi) = q11EdgeS004G013082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d333042c48c9b97 : q11EdgeS004G013082F01AtanPositive.lo = N3.frac (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94591904ef65cb58 : q11EdgeS004G013082F01AtanPositive.hi = N3.frac (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F01AtanPositive_exact : atanP q11EdgeS004G013082F01AtanMagnitude = q11EdgeS004G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082F01AtanMagnitude q11EdgeS004G013082F01AtanReduced q11EdgeS004G013082F01AtanShifted q11EdgeS004G013082F01AtanPositive
    q11EdgeS004G013082F01AtanReduced_exact q11EdgeS004G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01AtanMagnitude = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (20314918119720220024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16415103663670220024548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082F01AtanShifted.lo = N3.frac (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bab2a006d4d3693
  have hBridge24 : q11EdgeS004G013082F01AtanShifted.hi = N3.frac (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8125dc54af61c24
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3205520336771749397420434118886450986874643906127009436170165496311524676789415985543908316886961084628353467087366597199041779300373100781685602945904349220510524019 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F01AtanShifted.hi) = N3.frac (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3205520336756377596919826420739165524175771619615831368223921234048523481201138441505427311967921454894787373805577519685343871554201571194594703640214618317213506957 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F01AtanShifted.lo) = N3.frac (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082F01AtanPositive.lo = N3.frac (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d333042c48c9b97
  have hBridge46 : q11EdgeS004G013082F01AtanPositive.hi = N3.frac (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94591904ef65cb58
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F01AtanShifted.hi) = q11EdgeS004G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F01AtanShifted.lo) = q11EdgeS004G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082F01AtanValue_exact : atanI q11EdgeS004G013082F01AtanArgument = q11EdgeS004G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082F01AtanArgument q11EdgeS004G013082F01AtanMagnitude q11EdgeS004G013082F01AtanPositive q11EdgeS004G013082F01AtanValue
    q11EdgeS004G013082F01AtanMagnitude_exact q11EdgeS004G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01AtanArgument = N3.frac (20314918119720220024549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (20314918119720220024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20314918119720220024549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F01AtanPositive.lo = N3.frac (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d333042c48c9b97
  have hBridge10 : q11EdgeS004G013082F01AtanPositive.hi = N3.frac (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94591904ef65cb58
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1518574679407 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12494155329601850374280961424795642780534784375142486282607405942586805098681221114356403831913343397930493694550949072985149526609257159644552420070588115629046235136 rfl
  have hInt13 : (23343045218833424779516642362448297713305584966736052356276601786486922787943411664820414927414082195971631318595344974726182487599785854039387227633256084493105470861 : Int) * 1099511627776 < ((1518574679407 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4407186431093326315933467327131421671682235256629584088840998534134934081022666188326190929203843602177006799723541471284736779216889572521534235929411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS004G013082F01AtanPositive.lo) = N3.frac (1518574679407) 1099511627776 := root129_rdn_cert (1518574679407 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1518574679409 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12494287052093884505687029060694969427324723913768179114356981553790539073786933041073016003038729693660600428751804789066149481609684687439879737690887378286074134527 rfl
  have hInt17 : (23343045218848796580101756769399059059455529397006865746483931146908784335388931231242504628231641262218610385682719987240417897817329836347827558468076549057232921203 : Int) * 1099511627776 ≤ (1518574679409 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4407054708601292184527399691232095024892295718003891257091422922931200105916954261609578758078457306446900065522685755203736824216462044726206918309112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS004G013082F01AtanPositive.hi) = N3.frac (1518574679409) 1099511627776 := root129_rup_cert (1518574679409 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082F01AtanValue.lo = N3.frac (1518574679407) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082F01AtanValue.hi = N3.frac (1518574679409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1518574679407 : Int) * 1099511627776 = (1518574679407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082F01AtanPositive.lo) = q11EdgeS004G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1518574679409 : Int) * 1099511627776 = (1518574679409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082F01AtanPositive.hi) = q11EdgeS004G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082F01 : EV := ⟨⟨((2303251892453 : Rat) / 1099511627776), ((2303251892459 : Rat) / 1099511627776)⟩, ⟨((1440642428915 : Rat) / 1099511627776), ((360160607229 : Rat) / 274877906944)⟩, ⟨((1518574679407 : Rat) / 1099511627776), ((1518574679409 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082F01AtU_exact : edge q11EdgeS004G013082F01U q11EdgeS004G013082Y = q11EdgeS004G013082F01 := by
  refine q11Edge082_exact q11EdgeS004G013082F01U q11EdgeS004G013082Y q11EdgeS004G013082F01LogArgument q11EdgeS004G013082F01AtanArgument q11EdgeS004G013082F01LogValue q11EdgeS004G013082F01AtanValue q11EdgeS004G013082F01
    q11EdgeS004G013082F01LogArgument_exact q11EdgeS004G013082F01AtanArgument_exact q11EdgeS004G013082F01LogValue_exact q11EdgeS004G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F01U = N3.frac (20314918119720220024549) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (20314918119720220024549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20314918119720220024549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082F01LogValue.lo = N3.frac (1440642428915) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G013082F01LogValue.hi = N3.frac (360160607229) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1440642428915 : Int) * (1099511627776 : Int) = (1440642428915 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) = N3.frac (1440642428915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (360160607229 : Int) * (274877906944 : Int) = (360160607229 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) = N3.frac (360160607229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082F01AtanValue.lo = N3.frac (1518574679407) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082F01AtanValue.hi = N3.frac (1518574679409) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1440642428915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (341130801139 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (341130801139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20314918119720220024549 : Int) * (341130801139 : Int) * (6135302676018023681206654074880000 : Int) = (6930044293253346171511750617161311 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (6930044293253346171511750617161311) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1518574679407 : Int) * (9586410431278162001885396992 : Int) = (9253374198973301314941171875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.lo) = N3.frac (9253374198973301314941171875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6930044293253346171511750617161311 : Int) * 9586410431278162001885396992 + (9253374198973301314941171875 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (12852203780596259013074100617161311 : Int) * 6135302676018023681206654074880000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.lo)) = N3.frac (12852203780596259013074100617161311) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((360160607229 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (85282700285 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (85282700285) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20314918119720220024549 : Int) * (85282700285 : Int) * (306765133800901184060332703744000 : Int) = (346502214663683054481573541859293 : Int) * 5580025277611661005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (346502214663683054481573541859293) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1518574679409 : Int) * (9586410431278162001885396992 : Int) = (9253374198985488235116328125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.hi) = N3.frac (9253374198985488235116328125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((346502214663683054481573541859293 : Int) * 9586410431278162001885396992 + (9253374198985488235116328125 : Int) * 306765133800901184060332703744000) * (306765133800901184060332703744000 : Int) = (642610189031218678005296041859293 : Int) * 306765133800901184060332703744000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.hi)) = N3.frac (642610189031218678005296041859293) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2303251892453 : Int) * 6135302676018023681206654074880000 ≤ (12852203780596259013074100617161311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785729245020066738755289099534336 rfl
  have hInt80 : (12852203780596259013074100617161311 : Int) * 1099511627776 < ((2303251892453 : Int)+1) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4349573430997956942451364975345663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.lo))) = N3.frac (2303251892453) 1099511627776 := root129_rdn_cert (2303251892453 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (306765133800901184060332703744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2303251892459 : Int)-1) * 306765133800901184060332703744000 < (642610189031218678005296041859293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101074361803575386005218019770367 rfl
  have hInt84 : (642610189031218678005296041859293 : Int) * 1099511627776 ≤ (2303251892459 : Int) * 306765133800901184060332703744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205690771997325798055114683973632 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.hi))) = N3.frac (2303251892459) 1099511627776 := root129_rup_cert (2303251892459 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082F01.g.lo = N3.frac (2303251892453) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2303251892453 : Int) * 1099511627776 = (2303251892453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.lo))) = q11EdgeS004G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082F01.g.hi = N3.frac (2303251892459) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2303251892459 : Int) * 1099511627776 = (2303251892459 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F01AtanValue.hi))) = q11EdgeS004G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082F01.l.lo = N3.frac (1440642428915) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1440642428915 : Int) * 1099511627776 = (1440642428915 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.lo) = q11EdgeS004G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082F01.l.hi = N3.frac (360160607229) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (360160607229 : Int) * 274877906944 = (360160607229 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F01LogValue.hi) = q11EdgeS004G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082F01.a.lo = N3.frac (1518574679407) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1518574679407 : Int) * 1099511627776 = (1518574679407 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082F01AtanValue.lo = q11EdgeS004G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082F01.a.hi = N3.frac (1518574679409) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1518574679409 : Int) * 1099511627776 = (1518574679409 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082F01AtanValue.hi = q11EdgeS004G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082F01_exact : edge (q11EdgeS004G013082X + frequencyEdge 1) q11EdgeS004G013082Y = q11EdgeS004G013082F01 := by
  rw [q11EdgeS004G013082F01U_exact]
  exact q11EdgeS004G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
