/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082E2U : Rat := ((5003482356911602489 : Rat) / 12535586291083805000)
def q11EdgeS001G029082E2LogArgument : Rat := ((27367561559332957181875387265950995121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082E2AtanArgument : Rat := ((5003482356911602489 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082E2U_exact : q11EdgeS001G029082X - 2 = q11EdgeS001G029082E2U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 1 - (2 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (5003482356911602489 : Int) * 12535586291083805000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082X - (2 : Rat)) = N3.frac (5003482356911602489) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082E2U = N3.frac (5003482356911602489) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5003482356911602489 : Int) * 12535586291083805000 = (5003482356911602489 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - (2 : Rat)) = q11EdgeS001G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082E2LogArgument_exact : q11EdgeS001G029082E2U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082E2LogArgument := by
  have hBridge1 : q11EdgeS001G029082E2U = N3.frac (5003482356911602489) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5003482356911602489 : Int) * (5003482356911602489 : Int) * (157140923661208226299241533278025000000 : Int) = (25034835695925684675625387265950995121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082E2U * q11EdgeS001G029082E2U) = N3.frac (25034835695925684675625387265950995121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2U ^ 2) = (q11EdgeS001G029082E2U * q11EdgeS001G029082E2U) := pow_two q11EdgeS001G029082E2U
  have hBridge8 : (q11EdgeS001G029082E2U ^ 2) = N3.frac (25034835695925684675625387265950995121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25034835695925684675625387265950995121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082E2U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082E2LogArgument = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 = (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082E2U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082E2AtanArgument_exact : q11EdgeS001G029082E2U / q11EdgeS001G029082Y = q11EdgeS001G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G029082E2U = N3.frac (5003482356911602489) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5003482356911602489 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (5003482356911602489 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082E2U / q11EdgeS001G029082Y) = N3.frac (5003482356911602489) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082E2AtanArgument = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5003482356911602489 : Int) * 1527326377500000000 = (5003482356911602489 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082E2U / q11EdgeS001G029082Y) = q11EdgeS001G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082E2LogK : Int := -2
def q11EdgeS001G029082E2LogDown : Rat := ((765960933849 : Rat) / 1099511627776)
def q11EdgeS001G029082E2LogUp : Rat := ((382980466925 : Rat) / 549755813888)
def q11EdgeS001G029082E2LogY : Rat := ((-333550693927 : Rat) / 1865472561625)
theorem q11EdgeS001G029082E2LogK_exact : logRed q11EdgeS001G029082E2LogArgument = q11EdgeS001G029082E2LogK := by
  have hBridge1 : q11EdgeS001G029082E2LogArgument = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (35097442071238810235117924420695251281 : Int) * 27367561559332957181875387265950995121 + (-6112547795191986126200561639235338764 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082E2LogArgument.num = (27367561559332957181875387265950995121 : Int) ∧ q11EdgeS001G029082E2LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (35097442071238810235117924420695251281) (-6112547795191986126200561639235338764) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 27367561559332957181875387265950995121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27367561559332957181875387265950995121 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27367561559332957181875387265950995121 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27367561559332957181875387265950995121 : Int) * 4 * (39285230915302056574810383319506250000 : Int) = (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G029082E2LogArgument / pow2z (-2 : Int)) = N3.frac (27367561559332957181875387265950995121) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (27367561559332957181875387265950995121 : Int) * 3 ≤ (4 : Int) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75038238983209354753615371480172014637 rfl
  have hBridge43 : (q11EdgeS001G029082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt46 : (2 : Int) * 39285230915302056574810383319506250000 ≤ (27367561559332957181875387265950995121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3532222847394758396005395158840485363 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (124 : Int) - 126 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27367561559332957181875387265950995121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G029082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G029082E2LogDown_exact : rdn (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK) = q11EdgeS001G029082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G029082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G029082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G029082E2LogArgument = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := rfl
  have hInt11 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27367561559332957181875387265950995121 : Int) * 4 * (39285230915302056574810383319506250000 : Int) = (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK) = N3.frac (27367561559332957181875387265950995121) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (39285230915302056574810383319506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (765960933849 : Int) * 39285230915302056574810383319506250000 ≤ (27367561559332957181875387265950995121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3696277855525199665501078545687830896 rfl
  have hInt19 : (27367561559332957181875387265950995121 : Int) * 1099511627776 < ((765960933849 : Int)+1) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35588953059776856909309304773818419103 rfl
  have hBridge20 : (rdn (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK)) = N3.frac (765960933849) 1099511627776 := root129_rdn_cert (765960933849 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G029082E2LogDown = N3.frac (765960933849) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (765960933849 : Int) * 1099511627776 = (765960933849 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK)) = q11EdgeS001G029082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G029082E2LogUp_exact : rup (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK) = q11EdgeS001G029082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G029082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G029082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G029082E2LogArgument = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := rfl
  have hInt18 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27367561559332957181875387265950995121 : Int) * 4 * (39285230915302056574810383319506250000 : Int) = (27367561559332957181875387265950995121 : Int) * 157140923661208226299241533278025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK) = N3.frac (27367561559332957181875387265950995121) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (39285230915302056574810383319506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((765960933850 : Int)-1) * 39285230915302056574810383319506250000 < (27367561559332957181875387265950995121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3696277855525199665501078545687830895 rfl
  have hInt26 : (27367561559332957181875387265950995121 : Int) * 1099511627776 ≤ (765960933850 : Int) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35588953059776856909309304773818419104 rfl
  have hBridge27 : (rup (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK)) = N3.frac (765960933850) 1099511627776 := root129_rup_cert (765960933850 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G029082E2LogUp = N3.frac (382980466925) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (765960933850 : Int) * 549755813888 = (382980466925 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G029082E2LogArgument / pow2z q11EdgeS001G029082E2LogK)) = q11EdgeS001G029082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G029082E2LogY_exact : logCoordinate q11EdgeS001G029082E2LogDown = q11EdgeS001G029082E2LogY := by
  have hBridge1 : q11EdgeS001G029082E2LogDown = N3.frac (765960933849) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((765960933849 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-333550693927 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082E2LogDown - (1 : Rat)) = N3.frac (-333550693927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((765960933849 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1865472561625 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082E2LogDown + (1 : Rat)) = N3.frac (1865472561625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-333550693927 : Int) * 1099511627776 * (1865472561625 : Int) = (-333550693927 : Int) * 1099511627776 * (1865472561625 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082E2LogDown - (1 : Rat)) / (q11EdgeS001G029082E2LogDown + (1 : Rat))) = N3.frac (-333550693927) (1865472561625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082E2LogDown = ((q11EdgeS001G029082E2LogDown - (1 : Rat)) / (q11EdgeS001G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082E2LogDown = N3.frac (-333550693927) (1865472561625) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt23 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-333550693927 : Int) * 1865472561625 = (-333550693927 : Int) * 1865472561625 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082E2LogDown = q11EdgeS001G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082E2LogH0 : Rat := ((32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092 : Rat) / 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375)
def q11EdgeS001G029082E2LogH1 : Rat := ((3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373 : Rat) / 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375)
def q11EdgeS001G029082E2LogH2 : Rat := ((543446796805552740506007689607381450990971289181895884869676219616928183712 : Rat) / 2655056350870085078218135579232604789595388549841698048909221218109130859375)
def q11EdgeS001G029082E2LogH3 : Rat := ((111773920681825042418665929389015803308548182976653 : Rat) / 762949884831755355313933526257526293787417724609375)
def q11EdgeS001G029082E2LogH4 : Rat := ((3571015568064162069198076 : Rat) / 31319890903581654803765625)
def q11EdgeS001G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082E2LogP1 : Rat := ((111256065419183234681329 : Rat) / 3479987878175739422640625)
def q11EdgeS001G029082E2LogP2 : Rat := ((12377912092557579584946971258672143740181206241 : Rat) / 12110315632250085004983071845357560218847900390625)
def q11EdgeS001G029082E2LogP3 : Rat := ((1377117797522485320104957265648572109394518132748948465477284460974289 : Rat) / 42143751601112461559018025067184203009450611902249175379511447906494140625)
def q11EdgeS001G029082E2LogP4 : Rat := ((153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081 : Rat) / 146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625)
def q11EdgeS001G029082E2LogP5 : Rat := ((17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649 : Rat) / 510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625)
def q11EdgeS001G029082E2LogP6 : Rat := ((1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521 : Rat) / 1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625)
theorem q11EdgeS001G029082E2LogH6_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 6 0 = q11EdgeS001G029082E2LogH6 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082E2LogH5_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 5 1 = q11EdgeS001G029082E2LogH5 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3479987878175739422640625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH6)) = q11EdgeS001G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 5 0 q11EdgeS001G029082E2LogH6 q11EdgeS001G029082E2LogH5 q11EdgeS001G029082E2LogH6_exact hBridge32
theorem q11EdgeS001G029082E2LogH4_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 4 2 = q11EdgeS001G029082E2LogH4 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH4 = N3.frac (3571015568064162069198076) (31319890903581654803765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (1 : Int) * (3479987878175739422640625 : Int) = (10114187765380294061939 : Int) * 3479987878175739422640625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH5) = N3.frac (10114187765380294061939) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31319890903581654803765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3479987878175739422640625 + (10114187765380294061939 : Int) * 9) * (31319890903581654803765625 : Int) = (3571015568064162069198076 : Int) * 9 * 3479987878175739422640625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH5)) = N3.frac (3571015568064162069198076) (31319890903581654803765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31319890903581654803765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31319890903581654803765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3571015568064162069198076 : Int) * 31319890903581654803765625 = (3571015568064162069198076 : Int) * 31319890903581654803765625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH5)) = q11EdgeS001G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 4 1 q11EdgeS001G029082E2LogH5 q11EdgeS001G029082E2LogH4 q11EdgeS001G029082E2LogH5_exact hBridge32
theorem q11EdgeS001G029082E2LogH3_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 3 3 = q11EdgeS001G029082E2LogH3 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH3 = N3.frac (111773920681825042418665929389015803308548182976653) (762949884831755355313933526257526293787417724609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH4 = N3.frac (3571015568064162069198076) (31319890903581654803765625) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31319890903581654803765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108992840690250765044847646608218041969631103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (3571015568064162069198076 : Int) * (108992840690250765044847646608218041969631103515625 : Int) = (397297141653468196259754682971108762702439923004 : Int) * 3479987878175739422640625 * 31319890903581654803765625 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH4) = N3.frac (397297141653468196259754682971108762702439923004) (108992840690250765044847646608218041969631103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108992840690250765044847646608218041969631103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (762949884831755355313933526257526293787417724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108992840690250765044847646608218041969631103515625 + (397297141653468196259754682971108762702439923004 : Int) * 7) * (762949884831755355313933526257526293787417724609375 : Int) = (111773920681825042418665929389015803308548182976653 : Int) * 7 * 108992840690250765044847646608218041969631103515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH4)) = N3.frac (111773920681825042418665929389015803308548182976653) (762949884831755355313933526257526293787417724609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (762949884831755355313933526257526293787417724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (762949884831755355313933526257526293787417724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111773920681825042418665929389015803308548182976653 : Int) * 762949884831755355313933526257526293787417724609375 = (111773920681825042418665929389015803308548182976653 : Int) * 762949884831755355313933526257526293787417724609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH4)) = q11EdgeS001G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 3 2 q11EdgeS001G029082E2LogH4 q11EdgeS001G029082E2LogH3 q11EdgeS001G029082E2LogH4_exact hBridge32
theorem q11EdgeS001G029082E2LogH2_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 2 4 = q11EdgeS001G029082E2LogH2 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH2 = N3.frac (543446796805552740506007689607381450990971289181895884869676219616928183712) (2655056350870085078218135579232604789595388549841698048909221218109130859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH3 = N3.frac (111773920681825042418665929389015803308548182976653) (762949884831755355313933526257526293787417724609375) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (762949884831755355313933526257526293787417724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (111773920681825042418665929389015803308548182976653 : Int) * (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) = (12435526631535724862380573760860493071893579213556275087831975995102011837 : Int) * 3479987878175739422640625 * 762949884831755355313933526257526293787417724609375 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH3) = N3.frac (12435526631535724862380573760860493071893579213556275087831975995102011837) (2655056350870085078218135579232604789595388549841698048909221218109130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2655056350870085078218135579232604789595388549841698048909221218109130859375 + (12435526631535724862380573760860493071893579213556275087831975995102011837 : Int) * 5) * (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) = (543446796805552740506007689607381450990971289181895884869676219616928183712 : Int) * 5 * 2655056350870085078218135579232604789595388549841698048909221218109130859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH3)) = N3.frac (543446796805552740506007689607381450990971289181895884869676219616928183712) (2655056350870085078218135579232604789595388549841698048909221218109130859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (543446796805552740506007689607381450990971289181895884869676219616928183712 : Int) * 2655056350870085078218135579232604789595388549841698048909221218109130859375 = (543446796805552740506007689607381450990971289181895884869676219616928183712 : Int) * 2655056350870085078218135579232604789595388549841698048909221218109130859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH3)) = q11EdgeS001G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 2 3 q11EdgeS001G029082E2LogH3 q11EdgeS001G029082E2LogH2 q11EdgeS001G029082E2LogH3_exact hBridge32
theorem q11EdgeS001G029082E2LogH1_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 1 5 = q11EdgeS001G029082E2LogH1 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH1 = N3.frac (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373) (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH2 = N3.frac (543446796805552740506007689607381450990971289181895884869676219616928183712) (2655056350870085078218135579232604789595388549841698048909221218109130859375) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2655056350870085078218135579232604789595388549841698048909221218109130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (543446796805552740506007689607381450990971289181895884869676219616928183712 : Int) * (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) = (60461752377244154220823053949060198085953876212870251812937022776629724721684039509524347088313248 : Int) * 3479987878175739422640625 * 2655056350870085078218135579232604789595388549841698048909221218109130859375 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH2) = N3.frac (60461752377244154220823053949060198085953876212870251812937022776629724721684039509524347088313248) (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 + (60461752377244154220823053949060198085953876212870251812937022776629724721684039509524347088313248 : Int) * 3) * (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) = (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373 : Int) * 3 * 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH2)) = N3.frac (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373) (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373 : Int) * 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 = (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373 : Int) * 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH2)) = q11EdgeS001G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 1 4 q11EdgeS001G029082E2LogH2 q11EdgeS001G029082E2LogH1 q11EdgeS001G029082E2LogH2_exact hBridge32
theorem q11EdgeS001G029082E2LogH0_exact : hsum (q11EdgeS001G029082E2LogY ^ 2) 0 6 = q11EdgeS001G029082E2LogH0 := by
  have hBridge1 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt2 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge6 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge8 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E2LogH0 = N3.frac (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092) (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E2LogH1 = N3.frac (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373) (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375) := rfl
  have hInt19 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111256065419183234681329 : Int) * (3140316391344380452623498746950060664753340193837177141842765342042076908609626402592886926434016373 : Int) * (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) = (349379245872343811868345029573471879618730669280894416919956225349397701734175085028482253461753618276692372543452223399717 : Int) * 3479987878175739422640625 * 9239563916901408895208027079003001400002158952872920670089484957796341551663827089250087738037109375 := rfl
  have hBridge23 : ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH1) = N3.frac (349379245872343811868345029573471879618730669280894416919956225349397701734175085028482253461753618276692372543452223399717) (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 + (349379245872343811868345029573471879618730669280894416919956225349397701734175085028482253461753618276692372543452223399717 : Int) * 1) * (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) = (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092 : Int) * 1 * 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH1)) = N3.frac (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092) (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092 : Int) * 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 = (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092 : Int) * 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082E2LogY ^ 2) * q11EdgeS001G029082E2LogH1)) = q11EdgeS001G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 0 5 q11EdgeS001G029082E2LogH1 q11EdgeS001G029082E2LogH0 q11EdgeS001G029082E2LogH1_exact hBridge32
theorem q11EdgeS001G029082E2LogP0_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082E2LogP0 := by
  have hBridge1 : q11EdgeS001G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082E2LogP1_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082E2LogP1 := by
  have hBridge1 : q11EdgeS001G029082E2LogP1 = N3.frac (111256065419183234681329) (3479987878175739422640625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (111256065419183234681329 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP0 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111256065419183234681329 : Int) * 3479987878175739422640625 = (111256065419183234681329 : Int) * 3479987878175739422640625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP0 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 0 q11EdgeS001G029082E2LogP0 q11EdgeS001G029082E2LogP1 q11EdgeS001G029082E2LogP0_exact hBridge19
theorem q11EdgeS001G029082E2LogP2_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082E2LogP2 := by
  have hBridge1 : q11EdgeS001G029082E2LogP2 = N3.frac (12377912092557579584946971258672143740181206241) (12110315632250085004983071845357560218847900390625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP1 = N3.frac (111256065419183234681329) (3479987878175739422640625) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12110315632250085004983071845357560218847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111256065419183234681329 : Int) * (111256065419183234681329 : Int) * (12110315632250085004983071845357560218847900390625 : Int) = (12377912092557579584946971258672143740181206241 : Int) * 3479987878175739422640625 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP1 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (12377912092557579584946971258672143740181206241) (12110315632250085004983071845357560218847900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12110315632250085004983071845357560218847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12110315632250085004983071845357560218847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12377912092557579584946971258672143740181206241 : Int) * 12110315632250085004983071845357560218847900390625 = (12377912092557579584946971258672143740181206241 : Int) * 12110315632250085004983071845357560218847900390625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP1 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 1 q11EdgeS001G029082E2LogP1 q11EdgeS001G029082E2LogP2 q11EdgeS001G029082E2LogP1_exact hBridge19
theorem q11EdgeS001G029082E2LogP3_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082E2LogP3 := by
  have hBridge1 : q11EdgeS001G029082E2LogP3 = N3.frac (1377117797522485320104957265648572109394518132748948465477284460974289) (42143751601112461559018025067184203009450611902249175379511447906494140625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP2 = N3.frac (12377912092557579584946971258672143740181206241) (12110315632250085004983071845357560218847900390625) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (12110315632250085004983071845357560218847900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42143751601112461559018025067184203009450611902249175379511447906494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12377912092557579584946971258672143740181206241 : Int) * (111256065419183234681329 : Int) * (42143751601112461559018025067184203009450611902249175379511447906494140625 : Int) = (1377117797522485320104957265648572109394518132748948465477284460974289 : Int) * 12110315632250085004983071845357560218847900390625 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP2 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (1377117797522485320104957265648572109394518132748948465477284460974289) (42143751601112461559018025067184203009450611902249175379511447906494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42143751601112461559018025067184203009450611902249175379511447906494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42143751601112461559018025067184203009450611902249175379511447906494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1377117797522485320104957265648572109394518132748948465477284460974289 : Int) * 42143751601112461559018025067184203009450611902249175379511447906494140625 = (1377117797522485320104957265648572109394518132748948465477284460974289 : Int) * 42143751601112461559018025067184203009450611902249175379511447906494140625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP2 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 2 q11EdgeS001G029082E2LogP2 q11EdgeS001G029082E2LogP3 q11EdgeS001G029082E2LogP2_exact hBridge19
theorem q11EdgeS001G029082E2LogP4_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082E2LogP4 := by
  have hBridge1 : q11EdgeS001G029082E2LogP4 = N3.frac (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081) (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP3 = N3.frac (1377117797522485320104957265648572109394518132748948465477284460974289) (42143751601112461559018025067184203009450611902249175379511447906494140625) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (42143751601112461559018025067184203009450611902249175379511447906494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1377117797522485320104957265648572109394518132748948465477284460974289 : Int) * (111256065419183234681329 : Int) * (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 : Int) = (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081 : Int) * 42143751601112461559018025067184203009450611902249175379511447906494140625 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP3 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081) (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081 : Int) * 146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 = (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081 : Int) * 146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP3 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 3 q11EdgeS001G029082E2LogP3 q11EdgeS001G029082E2LogP4 q11EdgeS001G029082E2LogP3_exact hBridge19
theorem q11EdgeS001G029082E2LogP5_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082E2LogP5 := by
  have hBridge1 : q11EdgeS001G029082E2LogP5 = N3.frac (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649) (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP4 = N3.frac (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081) (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153212707771083158637845808436538412468139613166067518635794188739459223237106998381777350081 : Int) * (111256065419183234681329 : Int) * (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 : Int) = (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649 : Int) * 146659744712720776114413128238142879365113634172586042382372777107878437327997255384922027587890625 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP4 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649) (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649 : Int) * 510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 = (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649 : Int) * 510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP4 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 4 q11EdgeS001G029082E2LogP4 q11EdgeS001G029082E2LogP5 q11EdgeS001G029082E2LogP4_exact hBridge19
theorem q11EdgeS001G029082E2LogP6_exact : (q11EdgeS001G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082E2LogP6 := by
  have hBridge1 : q11EdgeS001G029082E2LogP6 = N3.frac (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521) (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625) := rfl
  have hBridge2 : q11EdgeS001G029082E2LogP5 = N3.frac (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649) (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625) := rfl
  have hBridge3 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hInt4 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge8 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge10 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge9.trans hBridge8
  have hInt11 : (510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17045843038829831455585315817104624157889653551357828686698885611950636004137006051243389170760561640361722107337649 : Int) * (111256065419183234681329 : Int) * (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 : Int) = (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521 : Int) * 510374133816616792137344631551121833646690801263727066529737146437971488437694107313818965973221780964173376560211181640625 * 3479987878175739422640625 := rfl
  have hBridge15 : (q11EdgeS001G029082E2LogP5 * (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521) (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521 : Int) * 1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 = (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521 : Int) * 1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 := rfl
  have hBridge19 : (q11EdgeS001G029082E2LogP5 * (q11EdgeS001G029082E2LogY ^ 2)) = q11EdgeS001G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2LogY ^ 2) 5 q11EdgeS001G029082E2LogP5 q11EdgeS001G029082E2LogP6 q11EdgeS001G029082E2LogP5_exact hBridge19
def q11EdgeS001G029082E2LogPositive : QI := ⟨((-1921709467121 : Rat) / 1099511627776), ((-1921709466251 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082E2LogPositive_exact : logPos q11EdgeS001G029082E2LogArgument q11EdgeS001G029082E2LogK = q11EdgeS001G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082E2LogArgument q11EdgeS001G029082E2LogK q11EdgeS001G029082E2LogDown q11EdgeS001G029082E2LogUp q11EdgeS001G029082E2LogY q11EdgeS001G029082E2LogH0 q11EdgeS001G029082E2LogP6 q11EdgeS001G029082E2LogPositive
    q11EdgeS001G029082E2LogDown_exact q11EdgeS001G029082E2LogUp_exact q11EdgeS001G029082E2LogY_exact q11EdgeS001G029082E2LogH0_exact q11EdgeS001G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2LogDown = N3.frac (765960933849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082E2LogUp = N3.frac (382980466925) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082E2LogY = N3.frac (-333550693927) (1865472561625) := rfl
  have hBridge7 : q11EdgeS001G029082E2LogH0 = N3.frac (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092) (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375) := rfl
  have hBridge8 : q11EdgeS001G029082E2LogP6 = N3.frac (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521) (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (765960933849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765960933848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1865472561625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865472561624 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-333550693927 : Int) * 1 < (0 : Int) * 1865472561625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333550693926 rfl
  have hBridge16 : q11EdgeS001G029082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082E2LogY) = N3.frac (333550693927) (1865472561625) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-333550693927) (1865472561625))
  have hInt18 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-333550693927 : Int) * (32502949676319201716521056817294147399360251148895699608293396450941601473308903845799077109774725819019615095836756666759092 : Int) * (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) = (-10841381419210629771700288041715856919532434166575159604092404470423290183974870446594001173781541351580156030040794794910538630736434284 : Int) * 1865472561625 * 32153570430446857904652711787720675519741520479614805191373440225592203771574728760770594856312972200742922723293304443359375 := rfl
  have hBridge22 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0) = N3.frac (-10841381419210629771700288041715856919532434166575159604092404470423290183974870446594001173781541351580156030040794794910538630736434284) (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10841381419210629771700288041715856919532434166575159604092404470423290183974870446594001173781541351580156030040794794910538630736434284 : Int) * (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) = (-21682762838421259543400576083431713839064868333150319208184808940846580367949740893188002347563082703160312060081589589821077261472868568 : Int) * 1 * 59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) = N3.frac (-21682762838421259543400576083431713839064868333150319208184808940846580367949740893188002347563082703160312060081589589821077261472868568) (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3313257979882280798418515827591023787843691643648535852202020346462307465587286916533420544426542998965572978175711981901292413451470565632916986942291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333550693927 : Int) * (1896453428253180875248548026623390460038498069548135490294795337672234452361008697818230290102868934904187946674188758720287599447119055521 : Int) * (3313257979882280798418515827591023787843691643648535852202020346462307465587286916533420544426542998965572978175711981901292413451470565632916986942291259765625 : Int) = (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 1865472561625 * 1776095799016269167216846347428261541018200042295964290930700354927718362595343979391466673685840575551581441060913884564084582962095737457275390625 := rfl
  have hBridge32 : ((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) = N3.frac (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967) (3313257979882280798418515827591023787843691643648535852202020346462307465587286916533420544426542998965572978175711981901292413451470565632916986942291259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1865472561625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-333550693927 : Int) * (-333550693927 : Int) * (3479987878175739422640625 : Int) = (111256065419183234681329 : Int) * 1865472561625 * 1865472561625 := rfl
  have hBridge37 : (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) = N3.frac (111256065419183234681329) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082E2LogY ^ 2) = (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogY) := pow_two q11EdgeS001G029082E2LogY
  have hBridge39 : (q11EdgeS001G029082E2LogY ^ 2) = N3.frac (111256065419183234681329) (3479987878175739422640625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3479987878175739422640625 - (111256065419183234681329 : Int) * 1) * (3479987878175739422640625 : Int) = (3368731812756556187959296 : Int) * 1 * 3479987878175739422640625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2)) = N3.frac (3368731812756556187959296) (3479987878175739422640625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3313257979882280798418515827591023787843691643648535852202020346462307465587286916533420544426542998965572978175711981901292413451470565632916986942291259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3479987878175739422640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3207332310177462761646855503974715376641560199434742801495876743350722244289072197440803548194826505537051679732194319058786816000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3368731812756556187959296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 3479987878175739422640625 * (3207332310177462761646855503974715376641560199434742801495876743350722244289072197440803548194826505537051679732194319058786816000000000000000000000000000000000 : Int) = (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 3313257979882280798418515827591023787843691643648535852202020346462307465587286916533420544426542998965572978175711981901292413451470565632916986942291259765625 * (3368731812756556187959296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))) = N3.frac (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967) (3207332310177462761646855503974715376641560199434742801495876743350722244289072197440803548194826505537051679732194319058786816000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3207332310177462761646855503974715376641560199434742801495876743350722244289072197440803548194826505537051679732194319058786816000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * (1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 : Int) = (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 1 * 3207332310177462761646855503974715376641560199434742801495876743350722244289072197440803548194826505537051679732194319058786816000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2)))) = N3.frac (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967) (1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G029082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G029082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G029082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G029082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((382980466925 : Int) * 1099511627776 - (765960933849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (765960933849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (765960933849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (765960933849 : Int) = (1 : Int) * 1099511627776 * (765960933849 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) / q11EdgeS001G029082E2LogDown) = N3.frac (1) (765960933849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21682762838421259543400576083431713839064868333150319208184808940846580367949740893188002347563082703160312060081589589821077261472868568 : Int) * 1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 - (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375) * (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Int) = (-2434780434731610808655949944251014733745855793500468811954102759979644784965882937719841745081718841168395259977477769443227762313774115820311606421397344914999 : Int) * 59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 * 1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) = N3.frac (-2434780434731610808655949944251014733745855793500468811954102759979644784965882937719841745081718841168395259977477769443227762313774115820311606421397344914999) (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2434780434731610808655949944251014733745855793500468811954102759979644784965882937719841745081718841168395259977477769443227762313774115820311606421397344914999 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000) * (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Int) = (-11772024495988572850256582321284925714520549138034444502172398650428418454741480664227649412950672897594413133281181879705845559304597044330951545390997344914999 : Int) * 6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogK : Rat) * L2.hi)) = N3.frac (-11772024495988572850256582321284925714520549138034444502172398650428418454741480664227649412950672897594413133281181879705845559304597044330951545390997344914999) (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21682762838421259543400576083431713839064868333150319208184808940846580367949740893188002347563082703160312060081589589821077261472868568 : Int) * 1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 + (632563356994086588384198412879418358635312794232630500116845358677018086465651274674953364174902453450823280871604932250934701288599582510014390520967 : Int) * 59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375) * (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) = (-12173902147090393049528113009118740327793707904819206702000032794990718860394655057041855189060552910496073254952811050608731657029613124980375566686382322694381 : Int) * 59981603396275553908824874264642121781787642466979429233626759889624306252388495621469283395581209054037313780711381696164608001708984375 * 1603666155088731380823427751987357688320780099717371400747938371675361122144536098720401774097413252768525839866097159529393408000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) = N3.frac (-12173902147090393049528113009118740327793707904819206702000032794990718860394655057041855189060552910496073254952811050608731657029613124980375566686382322694381) (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (765960933849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12173902147090393049528113009118740327793707904819206702000032794990718860394655057041855189060552910496073254952811050608731657029613124980375566686382322694381 : Int) * 765960933849 + (1 : Int) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000) * (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) = (-12173902147046426069270210752949321609797684444604281531173346090613003954419806039001416249654754550150033425824409239928950025029613124980375566686382322694381 : Int) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 * 765960933849 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) / q11EdgeS001G029082E2LogDown)) = N3.frac (-12173902147046426069270210752949321609797684444604281531173346090613003954419806039001416249654754550150033425824409239928950025029613124980375566686382322694381) (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12173902147046426069270210752949321609797684444604281531173346090613003954419806039001416249654754550150033425824409239928950025029613124980375566686382322694381 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000) * (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Int) = (-58860122453331236277206018659605149795676567201690690959355352778668742704466381259930089421869454316133865917830838434625760924709351686833340738398382322694381 : Int) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) / q11EdgeS001G029082E2LogDown)) + ((q11EdgeS001G029082E2LogK : Rat) * L2.lo)) = N3.frac (-58860122453331236277206018659605149795676567201690690959355352778668742704466381259930089421869454316133865917830838434625760924709351686833340738398382322694381) (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1921709467121 : Int) * 6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 ≤ (-11772024495988572850256582321284925714520549138034444502172398650428418454741480664227649412950672897594413133281181879705845559304597044330951545390997344914999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5963765238444699215392701933615806941696568660789145789812005632707657464299981881759606605213953879720783355128128567551942333517033468161758916415333152587776 rfl
  have hInt115 : (-11772024495988572850256582321284925714520549138034444502172398650428418454741480664227649412950672897594413133281181879705845559304597044330951545390997344914999 : Int) * 1099511627776 < ((-1921709467121 : Int)+1) * 6735397851372671799458396558346902290947276418812959883141341161036516713007051614625687451209135661627808527437608070023452313600000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771632612927972584065694624731095349250707758023814093329335528328859248707069732866080845995181781907025172309479502471509980082966531838241083584666847412223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogK : Rat) * L2.hi))) = N3.frac (-1921709467121) 1099511627776 := root129_rdn_cert (-1921709467121 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1921709466251 : Int)-1) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 < (-58860122453331236277206018659605149795676567201690690959355352778668742704466381259930089421869454316133865917830838434625760924709351686833340738398382322694381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24309553524586222376208975692776680200010826272204088961818616891137756698768758957489433559958199278986077115447777743358350256222137895540865209117440521273343 rfl
  have hInt119 : (-58860122453331236277206018659605149795676567201690690959355352778668742704466381259930089421869454316133865917830838434625760924709351686833340738398382322694381 : Int) * 1099511627776 ≤ (-1921709466251 : Int) * 33676989256863358997291982791734511454736382094064799415706705805182583565035258073128437256045678308139042637188040350117261568000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9367435732277136621083007098957831254725555821860710453888088914044826866266499115639003696087479029152965521740262606758911311777862104459134790882559478726656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) / q11EdgeS001G029082E2LogDown)) + ((q11EdgeS001G029082E2LogK : Rat) * L2.lo))) = N3.frac (-1921709466251) 1099511627776 := root129_rup_cert (-1921709466251 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082E2LogPositive.lo = N3.frac (-1921709467121) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082E2LogPositive.hi = N3.frac (-1921709466251) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1921709467121 : Int) * 1099511627776 = (-1921709467121 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogK : Rat) * L2.hi))) = q11EdgeS001G029082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1921709466251 : Int) * 1099511627776 = (-1921709466251 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082E2LogY * q11EdgeS001G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E2LogY) * q11EdgeS001G029082E2LogP6) / ((1 : Rat) - (q11EdgeS001G029082E2LogY ^ 2))))) + ((q11EdgeS001G029082E2LogUp - q11EdgeS001G029082E2LogDown) / q11EdgeS001G029082E2LogDown)) + ((q11EdgeS001G029082E2LogK : Rat) * L2.lo))) = q11EdgeS001G029082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082E2LogValue : QI := ⟨((-1921709467121 : Rat) / 1099511627776), ((-1921709466251 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082E2LogValue_exact : logI q11EdgeS001G029082E2LogArgument = q11EdgeS001G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082E2LogArgument q11EdgeS001G029082E2LogK q11EdgeS001G029082E2LogPositive q11EdgeS001G029082E2LogValue q11EdgeS001G029082E2LogK_exact q11EdgeS001G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2LogArgument = N3.frac (27367561559332957181875387265950995121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (27367561559332957181875387265950995121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27367561559332957181875387265950995120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082E2LogPositive.lo = N3.frac (-1921709467121) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082E2LogPositive.hi = N3.frac (-1921709466251) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082E2LogValue.lo = N3.frac (-1921709467121) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082E2LogValue.hi = N3.frac (-1921709466251) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1921709467121 : Int) * 1099511627776 = (-1921709467121 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082E2LogPositive.lo = q11EdgeS001G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1921709466251 : Int) * 1099511627776 = (-1921709466251 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082E2LogPositive.hi = q11EdgeS001G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082E2AtanMagnitude : Rat := ((5003482356911602489 : Rat) / 1527326377500000000)
def q11EdgeS001G029082E2AtanReduced : Rat := ((1527326377500000000 : Rat) / 5003482356911602489)
def q11EdgeS001G029082E2AtanRatio : Rat := ((1105823153088397511 : Rat) / 21541255805146409956)
def q11EdgeS001G029082E2AtanDown : Rat := ((3527723227 : Rat) / 68719476736)
def q11EdgeS001G029082E2AtanUp : Rat := ((56443571633 : Rat) / 1099511627776)
def q11EdgeS001G029082E2AtanIndex : Nat := 1
theorem q11EdgeS001G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082E2AtanArgument = q11EdgeS001G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082E2AtanArgument = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (5003482356911602489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5003482356911602489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082E2AtanMagnitude = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5003482356911602489 : Int) * 1527326377500000000 = (5003482356911602489 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082E2AtanArgument = q11EdgeS001G029082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082E2AtanMagnitude = q11EdgeS001G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G029082E2AtanMagnitude = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (5003482356911602489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3476155979411602488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (5003482356911602489 : Int) = (1527326377500000000 : Int) * 1 * (5003482356911602489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082E2AtanMagnitude) = N3.frac (1527326377500000000) (5003482356911602489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082E2AtanReduced = N3.frac (1527326377500000000) (5003482356911602489) := rfl
  have hInt14 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 5003482356911602489 = (1527326377500000000 : Int) * 5003482356911602489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082E2AtanMagnitude) = q11EdgeS001G029082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082E2AtanIndex_exact : atIdx q11EdgeS001G029082E2AtanReduced = q11EdgeS001G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G029082E2AtanReduced = N3.frac (1527326377500000000) (5003482356911602489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5003482356911602489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5003482356911602488 rfl
  have hInt12 : (1 : Int) * 5003482356911602489 ≤ (1527326377500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7215128663088397511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G029082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5003482356911602489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5003482356911602488 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1527326377500000000 : Int) * 8 < (3 : Int) * 5003482356911602489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2791836050734807466 rfl
  have hBridge25 : q11EdgeS001G029082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G029082E2AtanIndex]
theorem q11EdgeS001G029082E2AtanRatio_exact : (q11EdgeS001G029082E2AtanReduced - (q11EdgeS001G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082E2AtanReduced * ((q11EdgeS001G029082E2AtanIndex : Rat) / 4)) = q11EdgeS001G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G029082E2AtanReduced = N3.frac (1527326377500000000) (5003482356911602489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G029082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G029082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G029082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20013929427646409956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 4 - (1 : Int) * 5003482356911602489) * (20013929427646409956 : Int) = (1105823153088397511 : Int) * 5003482356911602489 * 4 := rfl
  have hBridge16 : (q11EdgeS001G029082E2AtanReduced - ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1105823153088397511) (20013929427646409956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (1 : Int) * (5003482356911602489 : Int) = (381831594375000000 : Int) * 5003482356911602489 * 4 := rfl
  have hBridge22 : (q11EdgeS001G029082E2AtanReduced * ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (381831594375000000) (5003482356911602489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5003482356911602489 + (381831594375000000 : Int) * 1) * (5003482356911602489 : Int) = (5385313951286602489 : Int) * 1 * 5003482356911602489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082E2AtanReduced * ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5385313951286602489) (5003482356911602489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20013929427646409956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5003482356911602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21541255805146409956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5385313951286602489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1105823153088397511 : Int) * 5003482356911602489 * (21541255805146409956 : Int) = (1105823153088397511 : Int) * 20013929427646409956 * (5385313951286602489 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082E2AtanReduced - ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082E2AtanReduced * ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1105823153088397511) (21541255805146409956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082E2AtanRatio = N3.frac (1105823153088397511) (21541255805146409956) := rfl
  have hInt35 : (21541255805146409956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21541255805146409956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1105823153088397511 : Int) * 21541255805146409956 = (1105823153088397511 : Int) * 21541255805146409956 := rfl
  have hBridge38 : ((q11EdgeS001G029082E2AtanReduced - ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082E2AtanReduced * ((q11EdgeS001G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082E2AtanDown_exact : rdn q11EdgeS001G029082E2AtanRatio = q11EdgeS001G029082E2AtanDown := by
  have hBridge1 : q11EdgeS001G029082E2AtanRatio = N3.frac (1105823153088397511) (21541255805146409956) := rfl
  have hInt2 : 0 < (21541255805146409956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56443571632 : Int) * 21541255805146409956 ≤ (1105823153088397511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3595564339832897344 rfl
  have hInt4 : (1105823153088397511 : Int) * 1099511627776 < ((56443571632 : Int)+1) * 21541255805146409956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17945691465313512611 rfl
  have hBridge5 : (rdn q11EdgeS001G029082E2AtanRatio) = N3.frac (56443571632) 1099511627776 := root129_rdn_cert (56443571632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56443571632 : Int) * 68719476736 = (3527723227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082E2AtanRatio) = q11EdgeS001G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082E2AtanUp_exact : rup q11EdgeS001G029082E2AtanRatio = q11EdgeS001G029082E2AtanUp := by
  have hBridge1 : q11EdgeS001G029082E2AtanRatio = N3.frac (1105823153088397511) (21541255805146409956) := rfl
  have hInt2 : 0 < (21541255805146409956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56443571633 : Int)-1) * 21541255805146409956 < (1105823153088397511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3595564339832897343 rfl
  have hInt4 : (1105823153088397511 : Int) * 1099511627776 ≤ (56443571633 : Int) * 21541255805146409956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17945691465313512612 rfl
  have hBridge5 : (rup q11EdgeS001G029082E2AtanRatio) = N3.frac (56443571633) 1099511627776 := root129_rup_cert (56443571633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082E2AtanUp = N3.frac (56443571633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56443571633 : Int) * 1099511627776 = (56443571633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082E2AtanRatio) = q11EdgeS001G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082E2AtanH0 : Rat := ((1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619 : Rat) / (495 * 2 ^ 360))
def q11EdgeS001G029082E2AtanH1 : Rat := ((81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069 : Rat) / (495 * 2 ^ 288))
def q11EdgeS001G029082E2AtanH2 : Rat := ((10406331748229504165746074760963315280730390120237684699485145584299 : Rat) / (495 * 2 ^ 216))
def q11EdgeS001G029082E2AtanH3 : Rat := ((2203258314579337475732827482609077553971377999 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G029082E2AtanH4 : Rat := ((51834027831069259708895 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082E2AtanP1 : Rat := ((12444831166315293529 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G029082E2AtanP2 : Rat := ((154873822758092469028374059637429273841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G029082E2AtanP3 : Rat := ((1927378576306299951401318723550101745612366864843236274889 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G029082E2AtanP4 : Rat := ((23985900975705040790386025720945494641869673902309999912899460387464566893281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G029082E2AtanP5 : Rat := ((298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G029082E2AtanP6 : Rat := ((3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G029082E2AtanH6_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 6 0 = q11EdgeS001G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082E2AtanH5_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 5 1 = q11EdgeS001G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12444831166315293529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH6)) = q11EdgeS001G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 5 0 q11EdgeS001G029082E2AtanH6 q11EdgeS001G029082E2AtanH5 q11EdgeS001G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29fd78ff9ef0ed96 : q11EdgeS001G029082E2AtanH4 = N3.frac (51834027831069259708895) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanH4_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 4 2 = q11EdgeS001G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH4 = N3.frac (51834027831069259708895) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_29fd78ff9ef0ed96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12444831166315293529 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-12444831166315293529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH5) = N3.frac (-12444831166315293529) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-12444831166315293529 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51834027831069259708895 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH5)) = N3.frac (51834027831069259708895) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51834027831069259708895 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51834027831069259708895 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH5)) = q11EdgeS001G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 4 1 q11EdgeS001G029082E2AtanH5 q11EdgeS001G029082E2AtanH4 q11EdgeS001G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b736e1ad1f1f490 : q11EdgeS001G029082E2AtanH3 = N3.frac (2203258314579337475732827482609077553971377999) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanH3_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 3 3 = q11EdgeS001G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH3 = N3.frac (2203258314579337475732827482609077553971377999) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3b736e1ad1f1f490
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH4 = N3.frac (51834027831069259708895) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_29fd78ff9ef0ed96
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12444831166315293529 : Int) * (51834027831069259708895 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-645065725027745039886946626158605017240455 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH4) = N3.frac (-645065725027745039886946626158605017240455) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-645065725027745039886946626158605017240455 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2203258314579337475732827482609077553971377999 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH4)) = N3.frac (2203258314579337475732827482609077553971377999) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2203258314579337475732827482609077553971377999 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2203258314579337475732827482609077553971377999 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH4)) = q11EdgeS001G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 3 2 q11EdgeS001G029082E2AtanH4 q11EdgeS001G029082E2AtanH3 q11EdgeS001G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a146c82b3139d258 : q11EdgeS001G029082E2AtanH2 = N3.frac (10406331748229504165746074760963315280730390120237684699485145584299) (((495 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanH2_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 2 4 = q11EdgeS001G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH2 = N3.frac (10406331748229504165746074760963315280730390120237684699485145584299) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a146c82b3139d258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH3 = N3.frac (2203258314579337475732827482609077553971377999) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3b736e1ad1f1f490
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12444831166315293529 : Int) * (2203258314579337475732827482609077553971377999 : Int) * (((99 * 2 ^ 216 : Nat) : Int) : Int) = (-3917025391531463469561995944011503768044864883335462938328238353 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH3) = N3.frac (-3917025391531463469561995944011503768044864883335462938328238353) (((99 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 216 : Nat) : Int) + (-3917025391531463469561995944011503768044864883335462938328238353 : Int) * 5) * (((495 * 2 ^ 216 : Nat) : Int) : Int) = (10406331748229504165746074760963315280730390120237684699485145584299 : Int) * 5 * ((99 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH3)) = N3.frac (10406331748229504165746074760963315280730390120237684699485145584299) (((495 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (10406331748229504165746074760963315280730390120237684699485145584299 : Int) * ((495 * 2 ^ 216 : Nat) : Int) = (10406331748229504165746074760963315280730390120237684699485145584299 : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH3)) = q11EdgeS001G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 2 3 q11EdgeS001G029082E2AtanH3 q11EdgeS001G029082E2AtanH2 q11EdgeS001G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0dcc4b77b7b5de5c : q11EdgeS001G029082E2AtanH1 = N3.frac (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069) (((495 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanH1_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 1 5 = q11EdgeS001G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH1 = N3.frac (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0dcc4b77b7b5de5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH2 = N3.frac (10406331748229504165746074760963315280730390120237684699485145584299) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a146c82b3139d258
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12444831166315293529 : Int) * (10406331748229504165746074760963315280730390120237684699485145584299 : Int) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (-129505041667382847823447600697740547017599553326073536274390557849221451496986398701171 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH2) = N3.frac (-129505041667382847823447600697740547017599553326073536274390557849221451496986398701171) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 288 : Nat) : Int) + (-129505041667382847823447600697740547017599553326073536274390557849221451496986398701171 : Int) * 3) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069 : Int) * 3 * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH2)) = N3.frac (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069 : Int) * ((495 * 2 ^ 288 : Nat) : Int) = (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069 : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH2)) = q11EdgeS001G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 1 4 q11EdgeS001G029082E2AtanH2 q11EdgeS001G029082E2AtanH1 q11EdgeS001G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e9283c875ee78fcd : q11EdgeS001G029082E2AtanH0 = N3.frac (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619) (((495 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanH0_exact : hsum (-q11EdgeS001G029082E2AtanDown ^ 2) 0 6 = q11EdgeS001G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge8 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (-12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E2AtanH0 = N3.frac (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e9283c875ee78fcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E2AtanH1 = N3.frac (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0dcc4b77b7b5de5c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12444831166315293529 : Int) * (81928828965947413107814623343527698069557665328236299841402165629522095555571020564253069 : Int) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (-1019590444135137548972719323443268351392055896544630047849143094289068413565174849735634701286183375374090501 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH1) = N3.frac (-1019590444135137548972719323443268351392055896544630047849143094289068413565174849735634701286183375374090501) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 360 : Nat) : Int) + (-1019590444135137548972719323443268351392055896544630047849143094289068413565174849735634701286183375374090501 : Int) * 1) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619 : Int) * 1 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH1)) = N3.frac (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619 : Int) * ((495 * 2 ^ 360 : Nat) : Int) = (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619 : Int) * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082E2AtanDown ^ 2)) * q11EdgeS001G029082E2AtanH1)) = q11EdgeS001G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E2AtanDown ^ 2) 0 5 q11EdgeS001G029082E2AtanH1 q11EdgeS001G029082E2AtanH0 q11EdgeS001G029082E2AtanH1_exact hBridge33
theorem q11EdgeS001G029082E2AtanP0_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a4de3e3f0f189376 : q11EdgeS001G029082E2AtanP1 = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP1_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP1 = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a4de3e3f0f189376
  have hBridge2 : q11EdgeS001G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP0 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12444831166315293529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (12444831166315293529 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP0 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 0 q11EdgeS001G029082E2AtanP0 q11EdgeS001G029082E2AtanP1 q11EdgeS001G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_be52633906f252d9 : q11EdgeS001G029082E2AtanP2 = N3.frac (154873822758092469028374059637429273841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP2_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP2 = N3.frac (154873822758092469028374059637429273841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_be52633906f252d9
  have hBridge2 : q11EdgeS001G029082E2AtanP1 = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a4de3e3f0f189376
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12444831166315293529 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (154873822758092469028374059637429273841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP1 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (154873822758092469028374059637429273841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154873822758092469028374059637429273841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (154873822758092469028374059637429273841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP1 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 1 q11EdgeS001G029082E2AtanP1 q11EdgeS001G029082E2AtanP2 q11EdgeS001G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b6520e0d0a522a8c : q11EdgeS001G029082E2AtanP3 = N3.frac (1927378576306299951401318723550101745612366864843236274889) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP3_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP3 = N3.frac (1927378576306299951401318723550101745612366864843236274889) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6520e0d0a522a8c
  have hBridge2 : q11EdgeS001G029082E2AtanP2 = N3.frac (154873822758092469028374059637429273841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_be52633906f252d9
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154873822758092469028374059637429273841 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1927378576306299951401318723550101745612366864843236274889 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP2 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (1927378576306299951401318723550101745612366864843236274889) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1927378576306299951401318723550101745612366864843236274889 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1927378576306299951401318723550101745612366864843236274889 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP2 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 2 q11EdgeS001G029082E2AtanP2 q11EdgeS001G029082E2AtanP3 q11EdgeS001G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_828008bd8f0fae41 : q11EdgeS001G029082E2AtanP4 = N3.frac (23985900975705040790386025720945494641869673902309999912899460387464566893281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP4_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP4 = N3.frac (23985900975705040790386025720945494641869673902309999912899460387464566893281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_828008bd8f0fae41
  have hBridge2 : q11EdgeS001G029082E2AtanP3 = N3.frac (1927378576306299951401318723550101745612366864843236274889) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6520e0d0a522a8c
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1927378576306299951401318723550101745612366864843236274889 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (23985900975705040790386025720945494641869673902309999912899460387464566893281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP3 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (23985900975705040790386025720945494641869673902309999912899460387464566893281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23985900975705040790386025720945494641869673902309999912899460387464566893281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (23985900975705040790386025720945494641869673902309999912899460387464566893281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP3 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 3 q11EdgeS001G029082E2AtanP3 q11EdgeS001G029082E2AtanP4 q11EdgeS001G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0efad75d7c58d4d2 : q11EdgeS001G029082E2AtanP5 = N3.frac (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP5_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP5 = N3.frac (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0efad75d7c58d4d2
  have hBridge2 : q11EdgeS001G029082E2AtanP4 = N3.frac (23985900975705040790386025720945494641869673902309999912899460387464566893281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_828008bd8f0fae41
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23985900975705040790386025720945494641869673902309999912899460387464566893281 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP4 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP4 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 4 q11EdgeS001G029082E2AtanP4 q11EdgeS001G029082E2AtanP5 q11EdgeS001G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39e0ac7ceb08bfc2 : q11EdgeS001G029082E2AtanP6 = N3.frac (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanP6_exact : (q11EdgeS001G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G029082E2AtanP6 = N3.frac (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_39e0ac7ceb08bfc2
  have hBridge2 : q11EdgeS001G029082E2AtanP5 = N3.frac (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0efad75d7c58d4d2
  have hBridge3 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3527723227 : Int) * (3527723227 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (12444831166315293529 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E2AtanDown ^ 2) = (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanDown) := pow_two q11EdgeS001G029082E2AtanDown
  have hBridge10 : (q11EdgeS001G029082E2AtanDown ^ 2) = N3.frac (12444831166315293529) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298500488014606499816371871636789870028267400512010006952247011179029241281954595453885132878649 : Int) * (12444831166315293529 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E2AtanP5 * (q11EdgeS001G029082E2AtanDown ^ 2)) = N3.frac (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E2AtanP5 * (q11EdgeS001G029082E2AtanDown ^ 2)) = q11EdgeS001G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E2AtanDown ^ 2) 5 q11EdgeS001G029082E2AtanP5 q11EdgeS001G029082E2AtanP6 q11EdgeS001G029082E2AtanP5_exact hBridge19
def q11EdgeS001G029082E2AtanSeries : QI := ⟨((251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459 : Rat) / (6435 * 2 ^ 468)), ((251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149 : Rat) / (6435 * 2 ^ 468))⟩
def q11EdgeS001G029082E2AtanShifted : QI := ⟨((138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267 : Rat) / (613689422607421875 * 2 ^ 468)), ((138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789 : Rat) / (613689422607421875 * 2 ^ 468))⟩
def q11EdgeS001G029082E2AtanPositive : QI := ⟨((596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Rat) / (613689422607421875 * 2 ^ 468)), ((596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Rat) / (613689422607421875 * 2 ^ 468))⟩
def q11EdgeS001G029082E2AtanValue : QI := ⟨((350339467365 : Rat) / 274877906944), ((700678934731 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_789c00cc4c253609 : q11EdgeS001G029082E2AtanSeries.lo = N3.frac (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af4b176b9934a9da : q11EdgeS001G029082E2AtanSeries.hi = N3.frac (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanSeries_exact : atser q11EdgeS001G029082E2AtanRatio = q11EdgeS001G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082E2AtanRatio q11EdgeS001G029082E2AtanDown q11EdgeS001G029082E2AtanUp q11EdgeS001G029082E2AtanH0 q11EdgeS001G029082E2AtanP6 q11EdgeS001G029082E2AtanSeries
    q11EdgeS001G029082E2AtanDown_exact q11EdgeS001G029082E2AtanUp_exact q11EdgeS001G029082E2AtanH0_exact q11EdgeS001G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2AtanDown = N3.frac (3527723227) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G029082E2AtanUp = N3.frac (56443571633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082E2AtanH0 = N3.frac (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e9283c875ee78fcd
  have hBridge7 : q11EdgeS001G029082E2AtanP6 = N3.frac (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_39e0ac7ceb08bfc2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3527723227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3527723227 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (3527723227 : Int) * (1161508988028912310256320176087278560199570805813073705952259887814154399018166004664795369499174324625433722619 : Int) * (((495 * 2 ^ 396 : Nat) : Int) : Int) = (4097482235438858904437451008731822556035143687097886732750755359382406732780610209597788974184284622303180618232121571513 : Int) * 68719476736 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) = N3.frac (4097482235438858904437451008731822556035143687097886732750755359382406732780610209597788974184284622303180618232121571513) (((495 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3527723227 : Int) * (3714788176404499704415305432064715746105569931226330250286288320426422002165340923179411565850685171480677171962321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) = N3.frac (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat)) = N3.frac (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((4097482235438858904437451008731822556035143687097886732750755359382406732780610209597788974184284622303180618232121571513 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) - ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat))) = N3.frac (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((4097482235438858904437451008731822556035143687097886732750755359382406732780610209597788974184284622303180618232121571513 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (13104744533287126954580507426993968304689253840459917817907662707587107441542517469073632869043902093296862841220152960529867 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (251547566046273330130502393267901762494449773721162301959531206883990203467560631290922075294649855135738540252060423281513614209702080465830789 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) + ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat))) = N3.frac (251547566046273330130502393267901762494449773721162301959531206883990203467560631290922075294649855135738540252060423281513614209702080465830789) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56443571633 : Int) * 68719476736 - (3527723227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G029082E2AtanUp - q11EdgeS001G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((251547566046273330130502393267901762494449773721162301959531206883990203467560631290922075294649855135738540252060423281513614209702080465830789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 468 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) + ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G029082E2AtanUp - q11EdgeS001G029082E2AtanDown)) = N3.frac (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082E2AtanSeries.lo = N3.frac (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_789c00cc4c253609
  have hBridge52 : q11EdgeS001G029082E2AtanSeries.hi = N3.frac (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af4b176b9934a9da
  have hInt53 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) - ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat))) = q11EdgeS001G029082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanH0) + ((q11EdgeS001G029082E2AtanDown * q11EdgeS001G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G029082E2AtanUp - q11EdgeS001G029082E2AtanDown)) = q11EdgeS001G029082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a374da592e6b3aad : q11EdgeS001G029082E2AtanShifted.lo = N3.frac (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92466dba078eb397 : q11EdgeS001G029082E2AtanShifted.hi = N3.frac (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanShifted_exact : atanS q11EdgeS001G029082E2AtanReduced = q11EdgeS001G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082E2AtanReduced q11EdgeS001G029082E2AtanRatio q11EdgeS001G029082E2AtanIndex q11EdgeS001G029082E2AtanSeries q11EdgeS001G029082E2AtanShifted
    q11EdgeS001G029082E2AtanIndex_exact q11EdgeS001G029082E2AtanRatio_exact q11EdgeS001G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G029082E2AtanSeries.lo = N3.frac (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_789c00cc4c253609
  have hBridge9 : q11EdgeS001G029082E2AtanSeries.hi = N3.frac (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af4b176b9934a9da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (251547566046273317156805305313646077459747420997133680317169904828671563738974550779685708167557560752841999898597350917619401401750649541262459 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G029082E2AtanSeries.lo) = N3.frac (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (251547566050733862500919254173248536313189959629065670104542051799295712492874403319854375515715413961558574798324601392147772205881942642230149 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G029082E2AtanSeries.hi) = N3.frac (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G029082E2AtanShifted.lo = N3.frac (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a374da592e6b3aad
  have hBridge21 : q11EdgeS001G029082E2AtanShifted.hi = N3.frac (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92466dba078eb397
  have hInt22 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G029082E2AtanSeries.lo) = q11EdgeS001G029082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G029082E2AtanSeries.hi) = q11EdgeS001G029082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G029082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2882fab9ed8d7e29 : q11EdgeS001G029082E2AtanPositive.lo = N3.frac (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e11d6aebfb49404c : q11EdgeS001G029082E2AtanPositive.hi = N3.frac (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E2AtanPositive_exact : atanP q11EdgeS001G029082E2AtanMagnitude = q11EdgeS001G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082E2AtanMagnitude q11EdgeS001G029082E2AtanReduced q11EdgeS001G029082E2AtanShifted q11EdgeS001G029082E2AtanPositive
    q11EdgeS001G029082E2AtanReduced_exact q11EdgeS001G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2AtanMagnitude = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (5003482356911602489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3476155979411602488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082E2AtanShifted.lo = N3.frac (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a374da592e6b3aad
  have hBridge24 : q11EdgeS001G029082E2AtanShifted.hi = N3.frac (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_92466dba078eb397
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) - (138571041787697500328848399032395956065030763968728564543021291125422996040278352920279860905441326470593252487377048896973921142375197541065123311931561564789 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082E2AtanShifted.hi) = N3.frac (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) - (138571041787272109574728262459148845326574938609544467963486805839140278510418699570432574996406433780368413337968308914510148281617789813920742427523718096267 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082E2AtanShifted.lo) = N3.frac (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082E2AtanPositive.lo = N3.frac (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2882fab9ed8d7e29
  have hBridge46 : q11EdgeS001G029082E2AtanPositive.hi = N3.frac (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e11d6aebfb49404c
  have hInt47 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082E2AtanShifted.hi) = q11EdgeS001G029082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082E2AtanShifted.lo) = q11EdgeS001G029082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082E2AtanValue_exact : atanI q11EdgeS001G029082E2AtanArgument = q11EdgeS001G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082E2AtanArgument q11EdgeS001G029082E2AtanMagnitude q11EdgeS001G029082E2AtanPositive q11EdgeS001G029082E2AtanValue
    q11EdgeS001G029082E2AtanMagnitude_exact q11EdgeS001G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2AtanArgument = N3.frac (5003482356911602489) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (5003482356911602489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5003482356911602489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082E2AtanPositive.lo = N3.frac (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2882fab9ed8d7e29
  have hBridge10 : q11EdgeS001G029082E2AtanPositive.hi = N3.frac (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e11d6aebfb49404c
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1401357869460 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) ≤ (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 291973694120183006245589413496584526341272600539503544815949017228234409069594842023234155849055468818624639681168847595627968876163631732612983693645778518016 rfl
  have hInt13 : (596122945715667744494381753134668278767202799835940056328216001071454979597137889472158368110269969661613243287001153820304583803392721140764931204369179780491 : Int) * 1099511627776 < ((1401357869460 : Int)+1) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175747024964040027822900456879346391515295615062785626975189925944506972831376721637169785285251385619726042972463437904601547271849899403387016306354221481983 rfl
  have hBridge14 : (rdn q11EdgeS001G029082E2AtanPositive.lo) = N3.frac (1401357869460) 1099511627776 := root129_rdn_cert (1401357869460 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1401357869462 : Int)-1) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) < (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 291975058110773360411737406193541556066825509072175456622125626987960771190530003052517487706038961945785989912339401803188222197311375591135628471164907552767 rfl
  have hInt17 : (596122945716093135250840493303336504676001074547003807497033327435749142985953237537869360928809720170140102142081428074960110077418290295410459669517090904693 : Int) * 1099511627776 ≤ (1401357869462 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175745660973449673656752464182389361789742706530113715169013316184780610710441560607886453428267892492564692741292883697041293950702155544864371528835092447232 rfl
  have hBridge18 : (rup q11EdgeS001G029082E2AtanPositive.hi) = N3.frac (1401357869462) 1099511627776 := root129_rup_cert (1401357869462 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082E2AtanValue.lo = N3.frac (350339467365) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082E2AtanValue.hi = N3.frac (700678934731) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401357869460 : Int) * 274877906944 = (350339467365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082E2AtanPositive.lo) = q11EdgeS001G029082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1401357869462 : Int) * 549755813888 = (700678934731 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082E2AtanPositive.hi) = q11EdgeS001G029082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082E2 : EV := ⟨⟨((-651638918971 : Rat) / 1099511627776), ((-162909729699 : Rat) / 274877906944)⟩, ⟨((-1921709467121 : Rat) / 2199023255552), ((-1921709466251 : Rat) / 2199023255552)⟩, ⟨((350339467365 : Rat) / 274877906944), ((700678934731 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082E2AtU_exact : edge q11EdgeS001G029082E2U q11EdgeS001G029082Y = q11EdgeS001G029082E2 := by
  refine q11Edge082_exact q11EdgeS001G029082E2U q11EdgeS001G029082Y q11EdgeS001G029082E2LogArgument q11EdgeS001G029082E2AtanArgument q11EdgeS001G029082E2LogValue q11EdgeS001G029082E2AtanValue q11EdgeS001G029082E2
    q11EdgeS001G029082E2LogArgument_exact q11EdgeS001G029082E2AtanArgument_exact q11EdgeS001G029082E2LogValue_exact q11EdgeS001G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E2U = N3.frac (5003482356911602489) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (5003482356911602489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5003482356911602489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082E2LogValue.lo = N3.frac (-1921709467121) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082E2LogValue.hi = N3.frac (-1921709466251) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1921709467121 : Int) * (2199023255552 : Int) = (-1921709467121 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) = N3.frac (-1921709467121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1921709466251 : Int) * (2199023255552 : Int) = (-1921709466251 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) = N3.frac (-1921709466251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082E2AtanValue.lo = N3.frac (350339467365) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082E2AtanValue.hi = N3.frac (700678934731) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1921709467121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4120732722673 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4120732722673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5003482356911602489 : Int) * (-4120732722673 : Int) * (27566045776072129981563535360000 : Int) = (-20618013475442666864080453533097 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (-20618013475442666864080453533097) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (350339467365 : Int) * (21535973262556351548096512 : Int) = (3344266934911655751796875 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.lo) = N3.frac (3344266934911655751796875) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20618013475442666864080453533097 : Int) * 21535973262556351548096512 + (3344266934911655751796875 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-16337351798755747501780453533097 : Int) * 27566045776072129981563535360000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.lo)) = N3.frac (-16337351798755747501780453533097) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1921709466251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4120732721803 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4120732721803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5003482356911602489 : Int) * (-4120732721803 : Int) * (27566045776072129981563535360000 : Int) = (-20618013471089637213567359367667 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (-20618013471089637213567359367667) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (700678934731 : Int) * (43071946525112703096193024 : Int) = (6688533869832857293453125 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.hi) = N3.frac (6688533869832857293453125) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20618013471089637213567359367667 : Int) * 43071946525112703096193024 + (6688533869832857293453125 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-16337351794396608545757359367667 : Int) * 27566045776072129981563535360000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.hi)) = N3.frac (-16337351794396608545757359367667) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-651638918971 : Int) * 27566045776072129981563535360000 ≤ (-16337351798755747501780453533097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25650012589188419988320554057728 rfl
  have hInt80 : (-16337351798755747501780453533097 : Int) * 1099511627776 < ((-651638918971 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916033186883709993242981302271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.lo))) = N3.frac (-651638918971) 1099511627776 := root129_rdn_cert (-651638918971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-651638918796 : Int)-1) * 27566045776072129981563535360000 < (-16337351794396608545757359367667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22082016791363348476332928401407 rfl
  have hInt84 : (-16337351794396608545757359367667 : Int) * 1099511627776 ≤ (-651638918796 : Int) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5484028984708781505230606958592 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.hi))) = N3.frac (-651638918796) 1099511627776 := root129_rup_cert (-651638918796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082E2.g.lo = N3.frac (-651638918971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-651638918971 : Int) * 1099511627776 = (-651638918971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.lo))) = q11EdgeS001G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082E2.g.hi = N3.frac (-162909729699) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-651638918796 : Int) * 274877906944 = (-162909729699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E2AtanValue.hi))) = q11EdgeS001G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082E2.l.lo = N3.frac (-1921709467121) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1921709467121 : Int) * 2199023255552 = (-1921709467121 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.lo) = q11EdgeS001G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082E2.l.hi = N3.frac (-1921709466251) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1921709466251 : Int) * 2199023255552 = (-1921709466251 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E2LogValue.hi) = q11EdgeS001G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082E2.a.lo = N3.frac (350339467365) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (350339467365 : Int) * 274877906944 = (350339467365 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082E2AtanValue.lo = q11EdgeS001G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082E2.a.hi = N3.frac (700678934731) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (700678934731 : Int) * 549755813888 = (700678934731 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082E2AtanValue.hi = q11EdgeS001G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082E2_exact : edge (q11EdgeS001G029082X - 2) q11EdgeS001G029082Y = q11EdgeS001G029082E2 := by
  rw [q11EdgeS001G029082E2U_exact]
  exact q11EdgeS001G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
