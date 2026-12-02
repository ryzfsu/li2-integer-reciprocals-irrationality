/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082F02U : Rat := ((6145080429663120840349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082F02LogArgument : Rat := ((37795713685554290143771701108347163946441801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082F02AtanArgument : Rat := ((6145080429663120840349 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082F02U_exact : q11EdgeS002G003082X + frequencyEdge 2 = q11EdgeS002G003082F02U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 2 + (5 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (6145080429663120840349 : Int) * 1255141045903107005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G003082X + frequencyEdge 2) = N3.frac (6145080429663120840349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082F02U = N3.frac (6145080429663120840349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6145080429663120840349 : Int) * 1255141045903107005000 = (6145080429663120840349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X + frequencyEdge 2) = q11EdgeS002G003082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082F02LogArgument_exact : q11EdgeS002G003082F02U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082F02LogArgument := by
  have hBridge1 : q11EdgeS002G003082F02U = N3.frac (6145080429663120840349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6145080429663120840349 : Int) * (6145080429663120840349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (37762013487028685837621076108347163946441801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082F02U * q11EdgeS002G003082F02U) = N3.frac (37762013487028685837621076108347163946441801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02U ^ 2) = (q11EdgeS002G003082F02U * q11EdgeS002G003082F02U) := pow_two q11EdgeS002G003082F02U
  have hBridge8 : (q11EdgeS002G003082F02U ^ 2) = N3.frac (37762013487028685837621076108347163946441801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37762013487028685837621076108347163946441801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082F02U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082F02LogArgument = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 = (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082F02U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082F02AtanArgument_exact : q11EdgeS002G003082F02U / q11EdgeS002G003082Y = q11EdgeS002G003082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G003082F02U = N3.frac (6145080429663120840349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6145080429663120840349 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (6145080429663120840349 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082F02U / q11EdgeS002G003082Y) = N3.frac (6145080429663120840349) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082F02AtanArgument = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6145080429663120840349 : Int) * 183576138225000000000 = (6145080429663120840349 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082F02U / q11EdgeS002G003082Y) = q11EdgeS002G003082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082F02LogK : Int := 5
def q11EdgeS002G003082F02LogDown : Rat := ((206085455703 : Rat) / 274877906944)
def q11EdgeS002G003082F02LogUp : Rat := ((824341822813 : Rat) / 1099511627776)
def q11EdgeS002G003082F02LogY : Rat := ((-68792451241 : Rat) / 480963362647)
theorem q11EdgeS002G003082F02LogK_exact : logRed q11EdgeS002G003082F02LogArgument = q11EdgeS002G003082F02LogK := by
  have hBridge1 : q11EdgeS002G003082F02LogArgument = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (587651586781830167784945149197326208798201 : Int) * 37795713685554290143771701108347163946441801 + (-14098645776582837167493833701206933706116576 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082F02LogArgument.num = (37795713685554290143771701108347163946441801 : Int) ∧ q11EdgeS002G003082F02LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (587651586781830167784945149197326208798201) (-14098645776582837167493833701206933706116576) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37795713685554290143771701108347163946441801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37795713685554290143771701108347163946441801 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37795713685554290143771701108347163946441801 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25206064721771925853130283399681120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37795713685554290143771701108347163946441801 : Int) * 1 * (25206064721771925853130283399681120400000000 : Int) = (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082F02LogArgument / pow2z (4 : Int)) = N3.frac (37795713685554290143771701108347163946441801) (25206064721771925853130283399681120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25206064721771925853130283399681120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25206064721771925853130283399681120399999999 rfl
  have hInt41 : (4 : Int) * 25206064721771925853130283399681120400000000 < (37795713685554290143771701108347163946441801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12562882169575167018793969726317010239325402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G003082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37795713685554290143771701108347163946441801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G003082F02LogDown_exact : rdn (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK) = q11EdgeS002G003082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogArgument = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37795713685554290143771701108347163946441801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK) = N3.frac (37795713685554290143771701108347163946441801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50412129443543851706260566799362240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824341822812 : Int) * 50412129443543851706260566799362240800000000 ≤ (37795713685554290143771701108347163946441801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34003812204364126140775311508487571159064576 rfl
  have hInt18 : (37795713685554290143771701108347163946441801 : Int) * 1099511627776 < ((824341822812 : Int)+1) * 50412129443543851706260566799362240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16408317239179725565485255290874669640935423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK)) = N3.frac (824341822812) 1099511627776 := root129_rdn_cert (824341822812 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F02LogDown = N3.frac (206085455703) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824341822812 : Int) * 274877906944 = (206085455703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK)) = q11EdgeS002G003082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F02LogUp_exact : rup (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK) = q11EdgeS002G003082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogArgument = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37795713685554290143771701108347163946441801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (37795713685554290143771701108347163946441801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK) = N3.frac (37795713685554290143771701108347163946441801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50412129443543851706260566799362240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824341822813 : Int)-1) * 50412129443543851706260566799362240800000000 < (37795713685554290143771701108347163946441801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34003812204364126140775311508487571159064575 rfl
  have hInt18 : (37795713685554290143771701108347163946441801 : Int) * 1099511627776 ≤ (824341822813 : Int) * 50412129443543851706260566799362240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16408317239179725565485255290874669640935424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK)) = N3.frac (824341822813) 1099511627776 := root129_rup_cert (824341822813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F02LogUp = N3.frac (824341822813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824341822813 : Int) * 1099511627776 = (824341822813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082F02LogArgument / pow2z q11EdgeS002G003082F02LogK)) = q11EdgeS002G003082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F02LogY_exact : logCoordinate q11EdgeS002G003082F02LogDown = q11EdgeS002G003082F02LogY := by
  have hBridge1 : q11EdgeS002G003082F02LogDown = N3.frac (206085455703) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206085455703 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68792451241 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082F02LogDown - (1 : Rat)) = N3.frac (-68792451241) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206085455703 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480963362647 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082F02LogDown + (1 : Rat)) = N3.frac (480963362647) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68792451241 : Int) * 274877906944 * (480963362647 : Int) = (-68792451241 : Int) * 274877906944 * (480963362647 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082F02LogDown - (1 : Rat)) / (q11EdgeS002G003082F02LogDown + (1 : Rat))) = N3.frac (-68792451241) (480963362647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082F02LogDown = ((q11EdgeS002G003082F02LogDown - (1 : Rat)) / (q11EdgeS002G003082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082F02LogDown = N3.frac (-68792451241) (480963362647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt23 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68792451241 : Int) * 480963362647 = (-68792451241 : Int) * 480963362647 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082F02LogDown = q11EdgeS002G003082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082F02LogH0 : Rat := ((2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532 : Rat) / 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785)
def q11EdgeS002G003082F02LogH1 : Rat := ((3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787 : Rat) / 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865)
def q11EdgeS002G003082F02LogH2 : Rat := ((8705759488933346429288462365443771721760320566247284042083620883251231072 : Rat) / 42891892675918477607752586155212372009802042887164298536518064879401292985)
def q11EdgeS002G003082F02LogH3 : Rat := ((5383353793960796078672720188752559916022701362895 : Rat) / 37083542601473235372797698745224715984818447624533)
def q11EdgeS002G003082F02LogH4 : Rat := ((2587174930425514245273428 : Rat) / 22901249864662253849814291)
def q11EdgeS002G003082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F02LogP1 : Rat := ((4732401347745362440081 : Rat) / 231325756208709634846609)
def q11EdgeS002G003082F02LogP2 : Rat := ((22395622516142122840440627545297502315286561 : Rat) / 53511605485531364174311253600612865778958798881)
def q11EdgeS002G003082F02LogP3 : Rat := ((105985074178987367219305369359829272244967587650194405093707051441 : Rat) / 12378612604882677520274916639310929872958742535978152535791649315844529)
def q11EdgeS002G003082F02LogP4 : Rat := ((501563907885532029226840186131044017618021645029200057381028054317446354346859547206721 : Rat) / 2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161)
def q11EdgeS002G003082F02LogP5 : Rat := ((2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401 : Rat) / 662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049)
def q11EdgeS002G003082F02LogP6 : Rat := ((11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481 : Rat) / 153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841)
theorem q11EdgeS002G003082F02LogH6_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 6 0 = q11EdgeS002G003082F02LogH6 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082F02LogH5_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 5 1 = q11EdgeS002G003082F02LogH5 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231325756208709634846609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH6)) = q11EdgeS002G003082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 5 0 q11EdgeS002G003082F02LogH6 q11EdgeS002G003082F02LogH5 q11EdgeS002G003082F02LogH6_exact hBridge32
theorem q11EdgeS002G003082F02LogH4_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 4 2 = q11EdgeS002G003082F02LogH4 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH4 = N3.frac (2587174930425514245273428) (22901249864662253849814291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2544583318295805983312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (1 : Int) * (2544583318295805983312699 : Int) = (4732401347745362440081 : Int) * 231325756208709634846609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH5) = N3.frac (4732401347745362440081) (2544583318295805983312699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2544583318295805983312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22901249864662253849814291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2544583318295805983312699 + (4732401347745362440081 : Int) * 9) * (22901249864662253849814291 : Int) = (2587174930425514245273428 : Int) * 9 * 2544583318295805983312699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH5)) = N3.frac (2587174930425514245273428) (22901249864662253849814291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22901249864662253849814291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22901249864662253849814291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2587174930425514245273428 : Int) * 22901249864662253849814291 = (2587174930425514245273428 : Int) * 22901249864662253849814291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH5)) = q11EdgeS002G003082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 4 1 q11EdgeS002G003082F02LogH5 q11EdgeS002G003082F02LogH4 q11EdgeS002G003082F02LogH5_exact hBridge32
theorem q11EdgeS002G003082F02LogH3_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 3 3 = q11EdgeS002G003082F02LogH3 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH3 = N3.frac (5383353793960796078672720188752559916022701362895) (37083542601473235372797698745224715984818447624533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH4 = N3.frac (2587174930425514245273428) (22901249864662253849814291) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22901249864662253849814291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5297648943067605053256814106460673712116921089219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (2587174930425514245273428 : Int) * (5297648943067605053256814106460673712116921089219 : Int) = (12243550127598717916558011755983743415111467668 : Int) * 231325756208709634846609 * 22901249864662253849814291 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH4) = N3.frac (12243550127598717916558011755983743415111467668) (5297648943067605053256814106460673712116921089219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5297648943067605053256814106460673712116921089219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37083542601473235372797698745224715984818447624533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5297648943067605053256814106460673712116921089219 + (12243550127598717916558011755983743415111467668 : Int) * 7) * (37083542601473235372797698745224715984818447624533 : Int) = (5383353793960796078672720188752559916022701362895 : Int) * 7 * 5297648943067605053256814106460673712116921089219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH4)) = N3.frac (5383353793960796078672720188752559916022701362895) (37083542601473235372797698745224715984818447624533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37083542601473235372797698745224715984818447624533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37083542601473235372797698745224715984818447624533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5383353793960796078672720188752559916022701362895 : Int) * 37083542601473235372797698745224715984818447624533 = (5383353793960796078672720188752559916022701362895 : Int) * 37083542601473235372797698745224715984818447624533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH4)) = q11EdgeS002G003082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 3 2 q11EdgeS002G003082F02LogH4 q11EdgeS002G003082F02LogH3 q11EdgeS002G003082F02LogH4_exact hBridge32
theorem q11EdgeS002G003082F02LogH2_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 2 4 = q11EdgeS002G003082F02LogH2 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH2 = N3.frac (8705759488933346429288462365443771721760320566247284042083620883251231072) (42891892675918477607752586155212372009802042887164298536518064879401292985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH3 = N3.frac (5383353793960796078672720188752559916022701362895) (37083542601473235372797698745224715984818447624533) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37083542601473235372797698745224715984818447624533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8578378535183695521550517231042474401960408577432859707303612975880258597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (5383353793960796078672720188752559916022701362895 : Int) * (8578378535183695521550517231042474401960408577432859707303612975880258597 : Int) = (25476190749930181547589026880259463959982397762884866956001581474194495 : Int) * 231325756208709634846609 * 37083542601473235372797698745224715984818447624533 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH3) = N3.frac (25476190749930181547589026880259463959982397762884866956001581474194495) (8578378535183695521550517231042474401960408577432859707303612975880258597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8578378535183695521550517231042474401960408577432859707303612975880258597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42891892675918477607752586155212372009802042887164298536518064879401292985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8578378535183695521550517231042474401960408577432859707303612975880258597 + (25476190749930181547589026880259463959982397762884866956001581474194495 : Int) * 5) * (42891892675918477607752586155212372009802042887164298536518064879401292985 : Int) = (8705759488933346429288462365443771721760320566247284042083620883251231072 : Int) * 5 * 8578378535183695521550517231042474401960408577432859707303612975880258597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH3)) = N3.frac (8705759488933346429288462365443771721760320566247284042083620883251231072) (42891892675918477607752586155212372009802042887164298536518064879401292985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42891892675918477607752586155212372009802042887164298536518064879401292985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42891892675918477607752586155212372009802042887164298536518064879401292985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8705759488933346429288462365443771721760320566247284042083620883251231072 : Int) * 42891892675918477607752586155212372009802042887164298536518064879401292985 = (8705759488933346429288462365443771721760320566247284042083620883251231072 : Int) * 42891892675918477607752586155212372009802042887164298536518064879401292985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH3)) = q11EdgeS002G003082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 2 3 q11EdgeS002G003082F02LogH3 q11EdgeS002G003082F02LogH2 q11EdgeS002G003082F02LogH3_exact hBridge32
theorem q11EdgeS002G003082F02LogH1_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 1 5 = q11EdgeS002G003082F02LogH1 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH1 = N3.frac (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787) (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH2 = N3.frac (8705759488933346429288462365443771721760320566247284042083620883251231072) (42891892675918477607752586155212372009802042887164298536518064879401292985) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42891892675918477607752586155212372009802042887164298536518064879401292985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (8705759488933346429288462365443771721760320566247284042083620883251231072 : Int) * (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) = (41199147938575146370612038160288248382146757083795668877750975397381996017524920000373085396832 : Int) * 231325756208709634846609 * 42891892675918477607752586155212372009802042887164298536518064879401292985 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH2) = N3.frac (41199147938575146370612038160288248382146757083795668877750975397381996017524920000373085396832) (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 + (41199147938575146370612038160288248382146757083795668877750975397381996017524920000373085396832 : Int) * 3) * (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) = (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787 : Int) * 3 * 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH2)) = N3.frac (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787) (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787 : Int) * 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 = (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787 : Int) * 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH2)) = q11EdgeS002G003082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 1 4 q11EdgeS002G003082F02LogH2 q11EdgeS002G003082F02LogH1 q11EdgeS002G003082F02LogH2_exact hBridge32
theorem q11EdgeS002G003082F02LogH0_exact : hsum (q11EdgeS002G003082F02LogY ^ 2) 0 6 = q11EdgeS002G003082F02LogH0 := by
  have hBridge1 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt2 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge6 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge8 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F02LogH0 = N3.frac (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532) (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F02LogH1 = N3.frac (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787) (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865) := rfl
  have hInt19 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4732401347745362440081 : Int) * (3348532317431793841455054336536134756298929273061636966693949888053133163418772269170761999642787 : Int) * (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) = (15846598851983122974739251091137683186653583577877823802824303857980340406232589136972999286716315212149947568691345747 : Int) * 231325756208709634846609 * 9921999508479656085253326895127539523750347547933523893448596737967253502203742047511166742737865 := rfl
  have hBridge23 : ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH1) = N3.frac (15846598851983122974739251091137683186653583577877823802824303857980340406232589136972999286716315212149947568691345747) (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 + (15846598851983122974739251091137683186653583577877823802824303857980340406232589136972999286716315212149947568691345747 : Int) * 1) * (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) = (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532 : Int) * 1 * 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH1)) = N3.frac (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532) (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532 : Int) * 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 = (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532 : Int) * 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F02LogY ^ 2) * q11EdgeS002G003082F02LogH1)) = q11EdgeS002G003082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 0 5 q11EdgeS002G003082F02LogH1 q11EdgeS002G003082F02LogH0 q11EdgeS002G003082F02LogH1_exact hBridge32
theorem q11EdgeS002G003082F02LogP0_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F02LogP0 := by
  have hBridge1 : q11EdgeS002G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082F02LogP1_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F02LogP1 := by
  have hBridge1 : q11EdgeS002G003082F02LogP1 = N3.frac (4732401347745362440081) (231325756208709634846609) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4732401347745362440081 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 1 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP0 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4732401347745362440081 : Int) * 231325756208709634846609 = (4732401347745362440081 : Int) * 231325756208709634846609 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP0 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 0 q11EdgeS002G003082F02LogP0 q11EdgeS002G003082F02LogP1 q11EdgeS002G003082F02LogP0_exact hBridge19
theorem q11EdgeS002G003082F02LogP2_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F02LogP2 := by
  have hBridge1 : q11EdgeS002G003082F02LogP2 = N3.frac (22395622516142122840440627545297502315286561) (53511605485531364174311253600612865778958798881) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP1 = N3.frac (4732401347745362440081) (231325756208709634846609) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53511605485531364174311253600612865778958798881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4732401347745362440081 : Int) * (4732401347745362440081 : Int) * (53511605485531364174311253600612865778958798881 : Int) = (22395622516142122840440627545297502315286561 : Int) * 231325756208709634846609 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP1 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (22395622516142122840440627545297502315286561) (53511605485531364174311253600612865778958798881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53511605485531364174311253600612865778958798881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53511605485531364174311253600612865778958798881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22395622516142122840440627545297502315286561 : Int) * 53511605485531364174311253600612865778958798881 = (22395622516142122840440627545297502315286561 : Int) * 53511605485531364174311253600612865778958798881 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP1 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 1 q11EdgeS002G003082F02LogP1 q11EdgeS002G003082F02LogP2 q11EdgeS002G003082F02LogP1_exact hBridge19
theorem q11EdgeS002G003082F02LogP3_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F02LogP3 := by
  have hBridge1 : q11EdgeS002G003082F02LogP3 = N3.frac (105985074178987367219305369359829272244967587650194405093707051441) (12378612604882677520274916639310929872958742535978152535791649315844529) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP2 = N3.frac (22395622516142122840440627545297502315286561) (53511605485531364174311253600612865778958798881) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (53511605485531364174311253600612865778958798881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12378612604882677520274916639310929872958742535978152535791649315844529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22395622516142122840440627545297502315286561 : Int) * (4732401347745362440081 : Int) * (12378612604882677520274916639310929872958742535978152535791649315844529 : Int) = (105985074178987367219305369359829272244967587650194405093707051441 : Int) * 53511605485531364174311253600612865778958798881 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP2 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (105985074178987367219305369359829272244967587650194405093707051441) (12378612604882677520274916639310929872958742535978152535791649315844529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12378612604882677520274916639310929872958742535978152535791649315844529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12378612604882677520274916639310929872958742535978152535791649315844529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105985074178987367219305369359829272244967587650194405093707051441 : Int) * 12378612604882677520274916639310929872958742535978152535791649315844529 = (105985074178987367219305369359829272244967587650194405093707051441 : Int) * 12378612604882677520274916639310929872958742535978152535791649315844529 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP2 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 2 q11EdgeS002G003082F02LogP2 q11EdgeS002G003082F02LogP3 q11EdgeS002G003082F02LogP2_exact hBridge19
theorem q11EdgeS002G003082F02LogP4_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F02LogP4 := by
  have hBridge1 : q11EdgeS002G003082F02LogP4 = N3.frac (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721) (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP3 = N3.frac (105985074178987367219305369359829272244967587650194405093707051441) (12378612604882677520274916639310929872958742535978152535791649315844529) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (12378612604882677520274916639310929872958742535978152535791649315844529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105985074178987367219305369359829272244967587650194405093707051441 : Int) * (4732401347745362440081 : Int) * (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 : Int) = (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721 : Int) * 12378612604882677520274916639310929872958742535978152535791649315844529 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP3 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721) (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721 : Int) * 2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 = (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721 : Int) * 2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP3 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 3 q11EdgeS002G003082F02LogP3 q11EdgeS002G003082F02LogP4 q11EdgeS002G003082F02LogP3_exact hBridge19
theorem q11EdgeS002G003082F02LogP5_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F02LogP5 := by
  have hBridge1 : q11EdgeS002G003082F02LogP5 = N3.frac (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401) (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP4 = N3.frac (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721) (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501563907885532029226840186131044017618021645029200057381028054317446354346859547206721 : Int) * (4732401347745362440081 : Int) * (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 : Int) = (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401 : Int) * 2863491921639150385354495496429304335858686161019776015425280443857793218529218484130206852161 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP4 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401) (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401 : Int) * 662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 = (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401 : Int) * 662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP4 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 4 q11EdgeS002G003082F02LogP4 q11EdgeS002G003082F02LogP5 q11EdgeS002G003082F02LogP4_exact hBridge19
theorem q11EdgeS002G003082F02LogP6_exact : (q11EdgeS002G003082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F02LogP6 := by
  have hBridge1 : q11EdgeS002G003082F02LogP6 = N3.frac (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481) (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841) := rfl
  have hBridge2 : q11EdgeS002G003082F02LogP5 = N3.frac (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401) (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049) := rfl
  have hBridge3 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hInt4 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge8 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge10 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge9.trans hBridge8
  have hInt11 : (662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2373601713657922595162863935941680436483880548207128372621292635761700577833685048065689540998579372282984401 : Int) * (4732401347745362440081 : Int) * (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 : Int) = (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481 : Int) * 662399434170707575441341787995399309955580977912833796583209611223599761196043495911511769587176970805804711975172049 * 231325756208709634846609 := rfl
  have hBridge15 : (q11EdgeS002G003082F02LogP5 * (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481) (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481 : Int) * 153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 = (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481 : Int) * 153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 := rfl
  have hBridge19 : (q11EdgeS002G003082F02LogP5 * (q11EdgeS002G003082F02LogY ^ 2)) = q11EdgeS002G003082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02LogY ^ 2) 5 q11EdgeS002G003082F02LogP5 q11EdgeS002G003082F02LogP6 q11EdgeS002G003082F02LogP5_exact hBridge19
def q11EdgeS002G003082F02LogPositive : QI := ⟨((873479468471 : Rat) / 274877906944), ((1746958936967 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082F02LogPositive_exact : logPos q11EdgeS002G003082F02LogArgument q11EdgeS002G003082F02LogK = q11EdgeS002G003082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082F02LogArgument q11EdgeS002G003082F02LogK q11EdgeS002G003082F02LogDown q11EdgeS002G003082F02LogUp q11EdgeS002G003082F02LogY q11EdgeS002G003082F02LogH0 q11EdgeS002G003082F02LogP6 q11EdgeS002G003082F02LogPositive
    q11EdgeS002G003082F02LogDown_exact q11EdgeS002G003082F02LogUp_exact q11EdgeS002G003082F02LogY_exact q11EdgeS002G003082F02LogH0_exact q11EdgeS002G003082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02LogDown = N3.frac (206085455703) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082F02LogUp = N3.frac (824341822813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082F02LogY = N3.frac (-68792451241) (480963362647) := rfl
  have hBridge7 : q11EdgeS002G003082F02LogH0 = N3.frac (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532) (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785) := rfl
  have hBridge8 : q11EdgeS002G003082F02LogP6 = N3.frac (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481) (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206085455703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206085455702 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480963362647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480963362646 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68792451241 : Int) * 1 < (0 : Int) * 480963362647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68792451240 rfl
  have hBridge16 : q11EdgeS002G003082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082F02LogY) = N3.frac (68792451241) (480963362647) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68792451241) (480963362647))
  have hInt18 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68792451241 : Int) * (2311060638253484871878988546495196292182741672045846928963645606747753512950523302470361280906284519054263274562662495532 : Int) * (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) = (-158983526272047197447066451637168252370705245935912737577281181063798694125935336330626623264399882067513541748528955323024490355212 : Int) * 480963362647 * 2295214039401501748904249295404058608996088088467969105160821302889773172544290713333388281619568203842113326993971149785 := rfl
  have hBridge22 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0) = N3.frac (-158983526272047197447066451637168252370705245935912737577281181063798694125935336330626623264399882067513541748528955323024490355212) (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-158983526272047197447066451637168252370705245935912737577281181063798694125935336330626623264399882067513541748528955323024490355212 : Int) * (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) = (-317967052544094394894132903274336504741410491871825475154562362127597388251870672661253246528799764135027083497057910646048980710424 : Int) * 1 * 1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) = N3.frac (-317967052544094394894132903274336504741410491871825475154562362127597388251870672661253246528799764135027083497057910646048980710424) (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73698040117033852763611157132063184393196145097251994548949576449151343373616441792722337213949732973308638200843836773697973915477821191782963812443127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68792451241 : Int) * (11232835948725454751642985224496146401949550856771679087030320343974865458678506568180052076727776871932911854751786699766220176481 : Int) * (73698040117033852763611157132063184393196145097251994548949576449151343373616441792722337213949732973308638200843836773697973915477821191782963812443127 : Int) = (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 480963362647 * 153230050021760306972264216917645872675597409592584456656695261940283735995368529970727579708844826524823808594557422053739140834408499231841 := rfl
  have hBridge32 : ((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) = N3.frac (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921) (73698040117033852763611157132063184393196145097251994548949576449151343373616441792722337213949732973308638200843836773697973915477821191782963812443127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480963362647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68792451241 : Int) * (-68792451241 : Int) * (231325756208709634846609 : Int) = (4732401347745362440081 : Int) * 480963362647 * 480963362647 := rfl
  have hBridge37 : (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) = N3.frac (4732401347745362440081) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082F02LogY ^ 2) = (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogY) := pow_two q11EdgeS002G003082F02LogY
  have hBridge39 : (q11EdgeS002G003082F02LogY ^ 2) = N3.frac (4732401347745362440081) (231325756208709634846609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231325756208709634846609 - (4732401347745362440081 : Int) * 1) * (231325756208709634846609 : Int) = (226593354860964272406528 : Int) * 1 * 231325756208709634846609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2)) = N3.frac (226593354860964272406528) (231325756208709634846609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (73698040117033852763611157132063184393196145097251994548949576449151343373616441792722337213949732973308638200843836773697973915477821191782963812443127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231325756208709634846609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72190345037626558817532764495120485348838914822879720542488190230941009784069490146686167721661867288303474697415588615846546808937119415618628887773184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226593354860964272406528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 231325756208709634846609 * (72190345037626558817532764495120485348838914822879720542488190230941009784069490146686167721661867288303474697415588615846546808937119415618628887773184 : Int) = (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 73698040117033852763611157132063184393196145097251994548949576449151343373616441792722337213949732973308638200843836773697973915477821191782963812443127 * (226593354860964272406528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))) = N3.frac (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921) (72190345037626558817532764495120485348838914822879720542488190230941009784069490146686167721661867288303474697415588615846546808937119415618628887773184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72190345037626558817532764495120485348838914822879720542488190230941009784069490146686167721661867288303474697415588615846546808937119415618628887773184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * (36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 : Int) = (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 1 * 72190345037626558817532764495120485348838914822879720542488190230941009784069490146686167721661867288303474697415588615846546808937119415618628887773184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2)))) = N3.frac (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921) (36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G003082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G003082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824341822813 : Int) * 274877906944 - (206085455703 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824341822812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206085455703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (824341822812 : Int) = (1 : Int) * 1099511627776 * (206085455703 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) / q11EdgeS002G003082F02LogDown) = N3.frac (1) (824341822812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-317967052544094394894132903274336504741410491871825475154562362127597388251870672661253246528799764135027083497057910646048980710424 : Int) * 36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 - (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895) * (1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880 : Int) = (-444748278867740140168465514924577501187795344097397309340052360963563822109695437041275388005054423331243374197163744325044904149536139675926286921563521 : Int) * 1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 * 36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) = N3.frac (-444748278867740140168465514924577501187795344097397309340052360963563822109695437041275388005054423331243374197163744325044904149536139675926286921563521) (1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-444748278867740140168465514924577501187795344097397309340052360963563822109695437041275388005054423331243374197163744325044904149536139675926286921563521 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880) * (29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000 : Int) = (93585871774732396139528848771019783692597145219903828545705199578911649727654579226893256679934620431891458489164347980967696686491139721129654626351212962140027586371 : Int) * 1544071268860345841375006351701188158850165678156038467158775179939571598159264094804120809602212161444268764361388978727828917857821720834065117877370880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogK : Rat) * L2.lo)) = N3.frac (93585871774732396139528848771019783692597145219903828545705199578911649727654579226893256679934620431891458489164347980967696686491139721129654626351212962140027586371) (29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-317967052544094394894132903274336504741410491871825475154562362127597388251870672661253246528799764135027083497057910646048980710424 : Int) * 36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 + (772734319300847822097951825695834590148512064656315508264232707751501280195676263386224474597136381292772340191163160701300007589439607462921 : Int) * 1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895) * (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) = (-4002734509214655835654536811305774604904365462462221494275108307308615214018602947620807769238096964541395354179038996978208503605824251239468084547622519 : Int) * 1103913862385150232494639188744716471154227891898176843369056175558137003453991398026360746305852546516064770821873040496698511080895 * 36095172518813279408766382247560242674419457411439860271244095115470504892034745073343083860830933644151737348707794307923273404468559707809314443886592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) = N3.frac (-4002734509214655835654536811305774604904365462462221494275108307308615214018602947620807769238096964541395354179038996978208503605824251239468084547622519) (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824341822812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4002734509214655835654536811305774604904365462462221494275108307308615214018602947620807769238096964541395354179038996978208503605824251239468084547622519 : Int) * 824341822812 + (1 : Int) * 13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920) * (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) = (-4002734509197797972769042536444934527354219583221688387900588510315567709192259719259839477344093272625726769287715203451816753382189038080128217399498359 : Int) * 13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 * 824341822812 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) / q11EdgeS002G003082F02LogDown)) = N3.frac (-4002734509197797972769042536444934527354219583221688387900588510315567709192259719259839477344093272625726769287715203451816753382189038080128217399498359) (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4002734509197797972769042536444934527354219583221688387900588510315567709192259719259839477344093272625726769287715203451816753382189038080128217399498359 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920) * (265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000 : Int) = (842272845984261931329685235271250855704493497185308179432330305157072378768700632620761686687606229227401869286521071425621262792401480082443668259898330207492001250981 : Int) * 13896641419743112572375057165310693429651491103404346204428976619456144383433376853237087286419909452998418879252500808550460260720395487506586060896337920 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) / q11EdgeS002G003082F02LogDown)) + ((q11EdgeS002G003082F02LogK : Rat) * L2.hi)) = N3.frac (842272845984261931329685235271250855704493497185308179432330305157072378768700632620761686687606229227401869286521071425621262792401480082443668259898330207492001250981) (265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493917873884 : Int) * 29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000 ≤ (93585871774732396139528848771019783692597145219903828545705199578911649727654579226893256679934620431891458489164347980967696686491139721129654626351212962140027586371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28355675937114480517977715635585800345158624433462242090524217891269302781928925262472308241463255109552278727179777875208515853777413440878498796212391936322642640896 rfl
  have hInt115 : (93585871774732396139528848771019783692597145219903828545705199578911649727654579226893256679934620431891458489164347980967696686491139721129654626351212962140027586371 : Int) * 1099511627776 < ((3493917873884 : Int)+1) * 29450822236258427455425383600257647683146775782700318663764480208198005641160280128557602111858599881062865531184939932400301320225176254922201497600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1095146299143946937447667964671847337988151349238076573240262316928702859231354866085293870395344771510586804005162057191785466447762814043702701387608063677357359103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogK : Rat) * L2.lo))) = N3.frac (3493917873884) 1099511627776 := root129_rdn_cert (3493917873884 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493917873934 : Int)-1) * 265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000 < (842272845984261931329685235271250855704493497185308179432330305157072378768700632620761686687606229227401869286521071425621262792401480082443668259898330207492001250981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99091675927802590208067354165025626939726193414247886717160936941257014784481225559283410650371917218776629745033792702527028797519022935573052156682125965947626848255 rfl
  have hInt119 : (842272845984261931329685235271250855704493497185308179432330305157072378768700632620761686687606229227401869286521071425621262792401480082443668259898330207492001250981 : Int) * 1099511627776 ≤ (3493917873934 : Int) * 265057400126325847098828452402318829148320982044302867973880321873782050770442521157018419006727398929565789780664459391602711882026586294299813478400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165965724198523256890761098237293202208594788630054981256719384932525035985961295597735008356355481710789160035630666689075683084507563358726761321717874034052373151744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) / q11EdgeS002G003082F02LogDown)) + ((q11EdgeS002G003082F02LogK : Rat) * L2.hi))) = N3.frac (3493917873934) 1099511627776 := root129_rup_cert (3493917873934 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082F02LogPositive.lo = N3.frac (873479468471) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G003082F02LogPositive.hi = N3.frac (1746958936967) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493917873884 : Int) * 274877906944 = (873479468471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogK : Rat) * L2.lo))) = q11EdgeS002G003082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493917873934 : Int) * 549755813888 = (1746958936967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082F02LogY * q11EdgeS002G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F02LogY) * q11EdgeS002G003082F02LogP6) / ((1 : Rat) - (q11EdgeS002G003082F02LogY ^ 2))))) + ((q11EdgeS002G003082F02LogUp - q11EdgeS002G003082F02LogDown) / q11EdgeS002G003082F02LogDown)) + ((q11EdgeS002G003082F02LogK : Rat) * L2.hi))) = q11EdgeS002G003082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082F02LogValue : QI := ⟨((873479468471 : Rat) / 274877906944), ((1746958936967 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082F02LogValue_exact : logI q11EdgeS002G003082F02LogArgument = q11EdgeS002G003082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082F02LogArgument q11EdgeS002G003082F02LogK q11EdgeS002G003082F02LogPositive q11EdgeS002G003082F02LogValue q11EdgeS002G003082F02LogK_exact q11EdgeS002G003082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02LogArgument = N3.frac (37795713685554290143771701108347163946441801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (37795713685554290143771701108347163946441801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37795713685554290143771701108347163946441800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F02LogPositive.lo = N3.frac (873479468471) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G003082F02LogPositive.hi = N3.frac (1746958936967) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G003082F02LogValue.lo = N3.frac (873479468471) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G003082F02LogValue.hi = N3.frac (1746958936967) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873479468471 : Int) * 274877906944 = (873479468471 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G003082F02LogPositive.lo = q11EdgeS002G003082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1746958936967 : Int) * 549755813888 = (1746958936967 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G003082F02LogPositive.hi = q11EdgeS002G003082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082F02AtanMagnitude : Rat := ((6145080429663120840349 : Rat) / 183576138225000000000)
def q11EdgeS002G003082F02AtanReduced : Rat := ((183576138225000000000 : Rat) / 6145080429663120840349)
def q11EdgeS002G003082F02AtanRatio : Rat := ((183576138225000000000 : Rat) / 6145080429663120840349)
def q11EdgeS002G003082F02AtanDown : Rat := ((32846453495 : Rat) / 1099511627776)
def q11EdgeS002G003082F02AtanUp : Rat := ((4105806687 : Rat) / 137438953472)
def q11EdgeS002G003082F02AtanIndex : Nat := 0
theorem q11EdgeS002G003082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082F02AtanArgument = q11EdgeS002G003082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082F02AtanArgument = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (6145080429663120840349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145080429663120840349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082F02AtanMagnitude = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6145080429663120840349 : Int) * 183576138225000000000 = (6145080429663120840349 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082F02AtanArgument = q11EdgeS002G003082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082F02AtanMagnitude = q11EdgeS002G003082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G003082F02AtanMagnitude = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (6145080429663120840349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5961504291438120840348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (6145080429663120840349 : Int) = (183576138225000000000 : Int) * 1 * (6145080429663120840349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082F02AtanMagnitude) = N3.frac (183576138225000000000) (6145080429663120840349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082F02AtanReduced = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hInt14 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 6145080429663120840349 = (183576138225000000000 : Int) * 6145080429663120840349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082F02AtanMagnitude) = q11EdgeS002G003082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082F02AtanIndex_exact : atIdx q11EdgeS002G003082F02AtanReduced = q11EdgeS002G003082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G003082F02AtanReduced = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6145080429663120840349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145080429663120840348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 6145080429663120840349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4676471323863120840348 rfl
  have hBridge13 : q11EdgeS002G003082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082F02AtanIndex]
theorem q11EdgeS002G003082F02AtanRatio_exact : (q11EdgeS002G003082F02AtanReduced - (q11EdgeS002G003082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082F02AtanReduced * ((q11EdgeS002G003082F02AtanIndex : Rat) / 4)) = q11EdgeS002G003082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G003082F02AtanReduced = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 6145080429663120840349) * (6145080429663120840349 : Int) = (183576138225000000000 : Int) * 6145080429663120840349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082F02AtanReduced - ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (6145080429663120840349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6145080429663120840349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082F02AtanReduced * ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082F02AtanReduced * ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (6145080429663120840349 : Int) = (183576138225000000000 : Int) * 6145080429663120840349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F02AtanReduced - ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F02AtanReduced * ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (6145080429663120840349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082F02AtanRatio = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hInt35 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6145080429663120840349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 6145080429663120840349 = (183576138225000000000 : Int) * 6145080429663120840349 := rfl
  have hBridge38 : ((q11EdgeS002G003082F02AtanReduced - ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F02AtanReduced * ((q11EdgeS002G003082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082F02AtanDown_exact : rdn q11EdgeS002G003082F02AtanRatio = q11EdgeS002G003082F02AtanDown := by
  have hBridge1 : q11EdgeS002G003082F02AtanRatio = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hInt2 : 0 < (6145080429663120840349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32846453495 : Int) * 6145080429663120840349 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4637408138511251930245 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((32846453495 : Int)+1) * 6145080429663120840349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507672291151868910103 rfl
  have hBridge5 : (rdn q11EdgeS002G003082F02AtanRatio) = N3.frac (32846453495) 1099511627776 := root129_rdn_cert (32846453495 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32846453495 : Int) * 1099511627776 = (32846453495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082F02AtanRatio) = q11EdgeS002G003082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082F02AtanUp_exact : rup q11EdgeS002G003082F02AtanRatio = q11EdgeS002G003082F02AtanUp := by
  have hBridge1 : q11EdgeS002G003082F02AtanRatio = N3.frac (183576138225000000000) (6145080429663120840349) := rfl
  have hInt2 : 0 < (6145080429663120840349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32846453496 : Int)-1) * 6145080429663120840349 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4637408138511251930244 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (32846453496 : Int) * 6145080429663120840349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1507672291151868910104 rfl
  have hBridge5 : (rup q11EdgeS002G003082F02AtanRatio) = N3.frac (32846453496) 1099511627776 := root129_rup_cert (32846453496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F02AtanUp = N3.frac (4105806687) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32846453496 : Int) * 137438953472 = (4105806687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082F02AtanRatio) = q11EdgeS002G003082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082F02AtanH0 : Rat := ((1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G003082F02AtanH1 : Rat := ((493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G003082F02AtanH2 : Rat := ((1223645041868317204689002066644681074438906102277237171955366640342687179893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G003082F02AtanH3 : Rat := ((144588304529525359970898266117160291188905725975199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G003082F02AtanH4 : Rat := ((13288474010196128142332711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F02AtanP1 : Rat := ((1078889507199197715025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082F02AtanP2 : Rat := ((1164002568744527698157377215021181110750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082F02AtanP3 : Rat := ((1255830157771383749189997912373007527214671590430090962590640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082F02AtanP4 : Rat := ((1354901980043858929758953386182208569873149390274314840064028483471380241950937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082F02AtanP5 : Rat := ((1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082F02AtanP6 : Rat := ((1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082F02AtanH6_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 6 0 = q11EdgeS002G003082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082F02AtanH5_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 5 1 = q11EdgeS002G003082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1078889507199197715025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH6)) = q11EdgeS002G003082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 5 0 q11EdgeS002G003082F02AtanH6 q11EdgeS002G003082F02AtanH5 q11EdgeS002G003082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a76488a5b7519c31 : q11EdgeS002G003082F02AtanH4 = N3.frac (13288474010196128142332711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanH4_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 4 2 = q11EdgeS002G003082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH4 = N3.frac (13288474010196128142332711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a76488a5b7519c31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1078889507199197715025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1078889507199197715025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH5) = N3.frac (-1078889507199197715025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1078889507199197715025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288474010196128142332711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH5)) = N3.frac (13288474010196128142332711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288474010196128142332711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288474010196128142332711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH5)) = q11EdgeS002G003082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 4 1 q11EdgeS002G003082F02AtanH5 q11EdgeS002G003082F02AtanH4 q11EdgeS002G003082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0089560d165ebccf : q11EdgeS002G003082F02AtanH3 = N3.frac (144588304529525359970898266117160291188905725975199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanH3_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 3 3 = q11EdgeS002G003082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH3 = N3.frac (144588304529525359970898266117160291188905725975199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0089560d165ebccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH4 = N3.frac (13288474010196128142332711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a76488a5b7519c31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1078889507199197715025 : Int) * (13288474010196128142332711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14336795176289847323790331678818251004513682775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH4) = N3.frac (-14336795176289847323790331678818251004513682775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14336795176289847323790331678818251004513682775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144588304529525359970898266117160291188905725975199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH4)) = N3.frac (144588304529525359970898266117160291188905725975199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144588304529525359970898266117160291188905725975199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144588304529525359970898266117160291188905725975199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH4)) = q11EdgeS002G003082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 3 2 q11EdgeS002G003082F02AtanH4 q11EdgeS002G003082F02AtanH3 q11EdgeS002G003082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2c1152c6738c15d : q11EdgeS002G003082F02AtanH2 = N3.frac (1223645041868317204689002066644681074438906102277237171955366640342687179893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanH2_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 2 4 = q11EdgeS002G003082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH2 = N3.frac (1223645041868317204689002066644681074438906102277237171955366640342687179893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2c1152c6738c15d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH3 = N3.frac (144588304529525359970898266117160291188905725975199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0089560d165ebccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1078889507199197715025 : Int) * (144588304529525359970898266117160291188905725975199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-155994804620627142444620274032291405908047651513353204581291430619664975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH3) = N3.frac (-155994804620627142444620274032291405908047651513353204581291430619664975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-155994804620627142444620274032291405908047651513353204581291430619664975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223645041868317204689002066644681074438906102277237171955366640342687179893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH3)) = N3.frac (1223645041868317204689002066644681074438906102277237171955366640342687179893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223645041868317204689002066644681074438906102277237171955366640342687179893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223645041868317204689002066644681074438906102277237171955366640342687179893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH3)) = q11EdgeS002G003082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 2 3 q11EdgeS002G003082F02AtanH3 q11EdgeS002G003082F02AtanH2 q11EdgeS002G003082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a46cfe2d3913e039 : q11EdgeS002G003082F02AtanH1 = N3.frac (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanH1_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 1 5 = q11EdgeS002G003082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH1 = N3.frac (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a46cfe2d3913e039
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH2 = N3.frac (1223645041868317204689002066644681074438906102277237171955366640342687179893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2c1152c6738c15d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1078889507199197715025 : Int) * (1223645041868317204689002066644681074438906102277237171955366640342687179893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-264035559241610080845674954424041107199348988980654403861430866865414025722470670390809344798465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH2) = N3.frac (-264035559241610080845674954424041107199348988980654403861430866865414025722470670390809344798465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-264035559241610080845674954424041107199348988980654403861430866865414025722470670390809344798465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH2)) = N3.frac (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH2)) = q11EdgeS002G003082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 1 4 q11EdgeS002G003082F02AtanH2 q11EdgeS002G003082F02AtanH1 q11EdgeS002G003082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4abd77e959c9e900 : q11EdgeS002G003082F02AtanH0 = N3.frac (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanH0_exact : hsum (-q11EdgeS002G003082F02AtanDown ^ 2) 0 6 = q11EdgeS002G003082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge8 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (-1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F02AtanH0 = N3.frac (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4abd77e959c9e900
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F02AtanH1 = N3.frac (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a46cfe2d3913e039
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1078889507199197715025 : Int) * (493148969738488618952404339170742497366025395675406135453905180540067342629605496384913432737550591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-532053248936950052965510178644870015399886946497693197389301400228902802213046667710650725480949271195297745242538329775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH1) = N3.frac (-532053248936950052965510178644870015399886946497693197389301400228902802213046667710650725480949271195297745242538329775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-532053248936950052965510178644870015399886946497693197389301400228902802213046667710650725480949271195297745242538329775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH1)) = N3.frac (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F02AtanDown ^ 2)) * q11EdgeS002G003082F02AtanH1)) = q11EdgeS002G003082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F02AtanDown ^ 2) 0 5 q11EdgeS002G003082F02AtanH1 q11EdgeS002G003082F02AtanH0 q11EdgeS002G003082F02AtanH1_exact hBridge33
theorem q11EdgeS002G003082F02AtanP0_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dbd8772a82b55db6 : q11EdgeS002G003082F02AtanP1 = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP1_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP1 = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbd8772a82b55db6
  have hBridge2 : q11EdgeS002G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP0 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1078889507199197715025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1078889507199197715025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP0 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 0 q11EdgeS002G003082F02AtanP0 q11EdgeS002G003082F02AtanP1 q11EdgeS002G003082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc4bf82112d30646 : q11EdgeS002G003082F02AtanP2 = N3.frac (1164002568744527698157377215021181110750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP2_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP2 = N3.frac (1164002568744527698157377215021181110750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc4bf82112d30646
  have hBridge2 : q11EdgeS002G003082F02AtanP1 = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbd8772a82b55db6
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1078889507199197715025 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1164002568744527698157377215021181110750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP1 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1164002568744527698157377215021181110750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1164002568744527698157377215021181110750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1164002568744527698157377215021181110750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP1 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 1 q11EdgeS002G003082F02AtanP1 q11EdgeS002G003082F02AtanP2 q11EdgeS002G003082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8948a6cf0eea7a36 : q11EdgeS002G003082F02AtanP3 = N3.frac (1255830157771383749189997912373007527214671590430090962590640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP3_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP3 = N3.frac (1255830157771383749189997912373007527214671590430090962590640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8948a6cf0eea7a36
  have hBridge2 : q11EdgeS002G003082F02AtanP2 = N3.frac (1164002568744527698157377215021181110750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc4bf82112d30646
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1164002568744527698157377215021181110750625 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1255830157771383749189997912373007527214671590430090962590640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP2 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1255830157771383749189997912373007527214671590430090962590640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255830157771383749189997912373007527214671590430090962590640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1255830157771383749189997912373007527214671590430090962590640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP2 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 2 q11EdgeS002G003082F02AtanP2 q11EdgeS002G003082F02AtanP3 q11EdgeS002G003082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_254c322084c79059 : q11EdgeS002G003082F02AtanP4 = N3.frac (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP4_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP4 = N3.frac (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_254c322084c79059
  have hBridge2 : q11EdgeS002G003082F02AtanP3 = N3.frac (1255830157771383749189997912373007527214671590430090962590640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8948a6cf0eea7a36
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255830157771383749189997912373007527214671590430090962590640625 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP3 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP3 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 3 q11EdgeS002G003082F02AtanP3 q11EdgeS002G003082F02AtanP4 q11EdgeS002G003082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e1ad782c7eff066 : q11EdgeS002G003082F02AtanP5 = N3.frac (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP5_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP5 = N3.frac (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e1ad782c7eff066
  have hBridge2 : q11EdgeS002G003082F02AtanP4 = N3.frac (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_254c322084c79059
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354901980043858929758953386182208569873149390274314840064028483471380241950937890625 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP4 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP4 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 4 q11EdgeS002G003082F02AtanP4 q11EdgeS002G003082F02AtanP5 q11EdgeS002G003082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ba1899c5170e4a8 : q11EdgeS002G003082F02AtanP6 = N3.frac (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanP6_exact : (q11EdgeS002G003082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G003082F02AtanP6 = N3.frac (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ba1899c5170e4a8
  have hBridge2 : q11EdgeS002G003082F02AtanP5 = N3.frac (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e1ad782c7eff066
  have hBridge3 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32846453495 : Int) * (32846453495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1078889507199197715025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F02AtanDown ^ 2) = (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanDown) := pow_two q11EdgeS002G003082F02AtanDown
  have hBridge10 : (q11EdgeS002G003082F02AtanDown ^ 2) = N3.frac (1078889507199197715025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1461789529552736177612769695745529104684599553637110545202579013054597876452003023183584647843193369140625 : Int) * (1078889507199197715025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F02AtanP5 * (q11EdgeS002G003082F02AtanDown ^ 2)) = N3.frac (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F02AtanP5 * (q11EdgeS002G003082F02AtanDown ^ 2)) = q11EdgeS002G003082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F02AtanDown ^ 2) 5 q11EdgeS002G003082F02AtanP5 q11EdgeS002G003082F02AtanP6 q11EdgeS002G003082F02AtanP5_exact hBridge19
def q11EdgeS002G003082F02AtanSeries : QI := ⟨((923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Rat) / (9009 * 2 ^ 520)), ((923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G003082F02AtanShifted : QI := ⟨((923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Rat) / (9009 * 2 ^ 520)), ((923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G003082F02AtanPositive : QI := ⟨((4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G003082F02AtanValue : QI := ⟨((847136069289 : Rat) / 549755813888), ((423568034645 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5ce8da31d255f94b : q11EdgeS002G003082F02AtanSeries.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c0cfa9aa51effe8 : q11EdgeS002G003082F02AtanSeries.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanSeries_exact : atser q11EdgeS002G003082F02AtanRatio = q11EdgeS002G003082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082F02AtanRatio q11EdgeS002G003082F02AtanDown q11EdgeS002G003082F02AtanUp q11EdgeS002G003082F02AtanH0 q11EdgeS002G003082F02AtanP6 q11EdgeS002G003082F02AtanSeries
    q11EdgeS002G003082F02AtanDown_exact q11EdgeS002G003082F02AtanUp_exact q11EdgeS002G003082F02AtanH0_exact q11EdgeS002G003082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02AtanDown = N3.frac (32846453495) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F02AtanUp = N3.frac (4105806687) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G003082F02AtanH0 = N3.frac (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4abd77e959c9e900
  have hBridge7 : q11EdgeS002G003082F02AtanP6 = N3.frac (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ba1899c5170e4a8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32846453495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32846453495 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (32846453495 : Int) * (1788967112265290702578586476019442358895086227484154201194257632682439899255457901210633579097654567913885600431871474579793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (58761225057106315164903417267408546157280549355073261818936056792952554254026883077045380055316514828557762539335618305602245441226535 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) = N3.frac (58761225057106315164903417267408546157280549355073261818936056792952554254026883077045380055316514828557762539335618305602245441226535) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32846453495 : Int) * (1577109385168098599300080290764550175861392864428768507409759035170707382146043993404503467506873670276831333553918847900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) = N3.frac (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat)) = N3.frac (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((58761225057106315164903417267408546157280549355073261818936056792952554254026883077045380055316514828557762539335618305602245441226535 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) - ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat))) = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((58761225057106315164903417267408546157280549355073261818936056792952554254026883077045380055316514828557762539335618305602245441226535 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (51802450076451993399484726820363875346025312287384384518755213057890709413913227327585109869030769603587904173537628512564159056396484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (923493508128385182236788501406589088861670234617042711815761260540962303995825932078380801550157735791935578412517397216267848139903988670123033624346598213955 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) + ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat))) = N3.frac (923493508128385182236788501406589088861670234617042711815761260540962303995825932078380801550157735791935578412517397216267848139903988670123033624346598213955) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4105806687 : Int) * 1099511627776 - (32846453495 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082F02AtanUp - q11EdgeS002G003082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((923493508128385182236788501406589088861670234617042711815761260540962303995825932078380801550157735791935578412517397216267848139903988670123033624346598213955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) + ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F02AtanUp - q11EdgeS002G003082F02AtanDown)) = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082F02AtanSeries.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ce8da31d255f94b
  have hBridge52 : q11EdgeS002G003082F02AtanSeries.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c0cfa9aa51effe8
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) - ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat))) = q11EdgeS002G003082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanH0) + ((q11EdgeS002G003082F02AtanDown * q11EdgeS002G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F02AtanUp - q11EdgeS002G003082F02AtanDown)) = q11EdgeS002G003082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_30e1a73cdc066cc9 : q11EdgeS002G003082F02AtanShifted.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0424160990bb610 : q11EdgeS002G003082F02AtanShifted.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanShifted_exact : atanS q11EdgeS002G003082F02AtanReduced = q11EdgeS002G003082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082F02AtanReduced q11EdgeS002G003082F02AtanRatio q11EdgeS002G003082F02AtanIndex q11EdgeS002G003082F02AtanSeries q11EdgeS002G003082F02AtanShifted
    q11EdgeS002G003082F02AtanIndex_exact q11EdgeS002G003082F02AtanRatio_exact q11EdgeS002G003082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02AtanSeries.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ce8da31d255f94b
  have hBridge5 : q11EdgeS002G003082F02AtanSeries.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c0cfa9aa51effe8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082F02AtanSeries.lo) = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082F02AtanSeries.hi) = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082F02AtanShifted.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30e1a73cdc066cc9
  have hBridge17 : q11EdgeS002G003082F02AtanShifted.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0424160990bb610
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082F02AtanSeries.lo) = q11EdgeS002G003082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082F02AtanSeries.hi) = q11EdgeS002G003082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8bd125370fa75155 : q11EdgeS002G003082F02AtanPositive.lo = N3.frac (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3aedb84df9696191 : q11EdgeS002G003082F02AtanPositive.hi = N3.frac (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F02AtanPositive_exact : atanP q11EdgeS002G003082F02AtanMagnitude = q11EdgeS002G003082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082F02AtanMagnitude q11EdgeS002G003082F02AtanReduced q11EdgeS002G003082F02AtanShifted q11EdgeS002G003082F02AtanPositive
    q11EdgeS002G003082F02AtanReduced_exact q11EdgeS002G003082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02AtanMagnitude = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (6145080429663120840349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5961504291438120840348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082F02AtanShifted.lo = N3.frac (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30e1a73cdc066cc9
  have hBridge24 : q11EdgeS002G003082F02AtanShifted.hi = N3.frac (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0424160990bb610
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (923493508156509014926585275419105898304876869865531832483029985639052449045090906073408070021821573474434577580696278038740600405569079483017741786670966409539 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F02AtanShifted.hi) = N3.frac (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (923493508128385182164990305600626626009984403244018380586170177710647547052831206780144278302474002715902616134040750545695012955380835551709109172181070870205 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F02AtanShifted.lo) = N3.frac (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082F02AtanPositive.lo = N3.frac (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd125370fa75155
  have hBridge46 : q11EdgeS002G003082F02AtanPositive.hi = N3.frac (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aedb84df9696191
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F02AtanShifted.hi) = q11EdgeS002G003082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F02AtanShifted.lo) = q11EdgeS002G003082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082F02AtanValue_exact : atanI q11EdgeS002G003082F02AtanArgument = q11EdgeS002G003082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082F02AtanArgument q11EdgeS002G003082F02AtanMagnitude q11EdgeS002G003082F02AtanPositive q11EdgeS002G003082F02AtanValue
    q11EdgeS002G003082F02AtanMagnitude_exact q11EdgeS002G003082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02AtanArgument = N3.frac (6145080429663120840349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (6145080429663120840349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145080429663120840349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F02AtanPositive.lo = N3.frac (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd125370fa75155
  have hBridge10 : q11EdgeS002G003082F02AtanPositive.hi = N3.frac (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aedb84df9696191
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694272138578 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1681145868358197227663798569464034590704750987855855119257389345617534589221338734882969506857846536284593594341492645957871541281732980484044519249719998400112748749737951232 rfl
  have hInt13 : (4544203391682422546649941046566588421482238484834426480507321214323719020947233632478526602784051188036971349851069768391595880437301540743272852690298587887845867766009280557 : Int) * 1099511627776 < ((1694272138578 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1267851730295436983031084028407949485527221831424341949588107847900272347959632571611368519318560518892640219389026222014332285140455170117699151255548839999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G003082F02AtanPositive.lo) = N3.frac (1694272138578) 1099511627776 := root129_rdn_cert (1694272138578 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694272138580 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1681145892099069474222950599277023388781991328818665581758188782285181078117722700687065005732975498140167513091205762161482419377126212677015777609031083705878453218101428223 rfl
  have hInt17 : (4544203391685104644363049812656864274601189550600648874557233730390831228176404098191338090751296411958981991993694922668207374847196757833540960351470836122556818479375468499 : Int) * 1099511627776 ≤ (1694272138580 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1267851706554564736471931998594960687449981490461531487087308411232625859063248605807273020443431557037066300639313105810721407045061937924727892896237754694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G003082F02AtanPositive.hi) = N3.frac (1694272138580) 1099511627776 := root129_rup_cert (1694272138580 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082F02AtanValue.lo = N3.frac (847136069289) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082F02AtanValue.hi = N3.frac (423568034645) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694272138578 : Int) * 549755813888 = (847136069289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082F02AtanPositive.lo) = q11EdgeS002G003082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694272138580 : Int) * 274877906944 = (423568034645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082F02AtanPositive.hi) = q11EdgeS002G003082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082F02 : EV := ⟨⟨((1708829353919 : Rat) / 549755813888), ((1708829353981 : Rat) / 549755813888)⟩, ⟨((873479468471 : Rat) / 549755813888), ((1746958936967 : Rat) / 1099511627776)⟩, ⟨((847136069289 : Rat) / 549755813888), ((423568034645 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G003082F02AtU_exact : edge q11EdgeS002G003082F02U q11EdgeS002G003082Y = q11EdgeS002G003082F02 := by
  refine q11Edge082_exact q11EdgeS002G003082F02U q11EdgeS002G003082Y q11EdgeS002G003082F02LogArgument q11EdgeS002G003082F02AtanArgument q11EdgeS002G003082F02LogValue q11EdgeS002G003082F02AtanValue q11EdgeS002G003082F02
    q11EdgeS002G003082F02LogArgument_exact q11EdgeS002G003082F02AtanArgument_exact q11EdgeS002G003082F02LogValue_exact q11EdgeS002G003082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F02U = N3.frac (6145080429663120840349) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (6145080429663120840349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145080429663120840349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082F02LogValue.lo = N3.frac (873479468471) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G003082F02LogValue.hi = N3.frac (1746958936967) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873479468471 : Int) * (549755813888 : Int) = (873479468471 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) = N3.frac (873479468471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1746958936967 : Int) * (1099511627776 : Int) = (1746958936967 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) = N3.frac (1746958936967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082F02AtanValue.lo = N3.frac (847136069289) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082F02AtanValue.hi = N3.frac (423568034645) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873479468471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323723654583 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) - (1 : Rat)) = N3.frac (323723654583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6145080429663120840349 : Int) * (323723654583 : Int) * (690021087234698159521729085440000 : Int) = (1989307894397017357974928365169467 : Int) * 1255141045903107005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) - (1 : Rat))) = N3.frac (1989307894397017357974928365169467) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (847136069289 : Int) * (2156315897608431748505403392 : Int) = (485981150472439504600078125 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.lo) = N3.frac (485981150472439504600078125) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1989307894397017357974928365169467 : Int) * 2156315897608431748505403392 + (485981150472439504600078125 : Int) * 690021087234698159521729085440000) * (690021087234698159521729085440000 : Int) = (2144821862548197999446953365169467 : Int) * 690021087234698159521729085440000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.lo)) = N3.frac (2144821862548197999446953365169467) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1746958936967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647447309191 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) - (1 : Rat)) = N3.frac (647447309191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6145080429663120840349 : Int) * (647447309191 : Int) * (1380042174469396319043458170880000 : Int) = (3978615788947661726691434751347659 : Int) * 1255141045903107005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) - (1 : Rat))) = N3.frac (3978615788947661726691434751347659) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (423568034645 : Int) * (1078157948804215874252701696 : Int) = (242990575236506590016015625 : Int) * 251028209180621401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.hi) = N3.frac (242990575236506590016015625) (1078157948804215874252701696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3978615788947661726691434751347659 : Int) * 1078157948804215874252701696 + (242990575236506590016015625 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (4289643725250390161911934751347659 : Int) * 1380042174469396319043458170880000 * 1078157948804215874252701696 := rfl
  have hBridge77 : ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.hi)) = N3.frac (4289643725250390161911934751347659) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690021087234698159521729085440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3417658707838 : Int) * 690021087234698159521729085440000 ≤ (2144821862548197999446953365169467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410925118477020073069703585595392 rfl
  have hInt80 : (2144821862548197999446953365169467 : Int) * 1099511627776 < ((3417658707838 : Int)+1) * 690021087234698159521729085440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279095968757678086452025499844607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.lo))) = N3.frac (3417658707838) 1099511627776 := root129_rdn_cert (3417658707838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3417658707962 : Int)-1) * 1380042174469396319043458170880000 < (4289643725250390161911934751347659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395035625172983116677202401296383 rfl
  have hInt84 : (4289643725250390161911934751347659 : Int) * 1099511627776 ≤ (3417658707962 : Int) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 985006549296413202366255769583616 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.hi))) = N3.frac (3417658707962) 1099511627776 := root129_rup_cert (3417658707962 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082F02.g.lo = N3.frac (1708829353919) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3417658707838 : Int) * 549755813888 = (1708829353919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.lo))) = q11EdgeS002G003082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082F02.g.hi = N3.frac (1708829353981) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3417658707962 : Int) * 549755813888 = (1708829353981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F02AtanValue.hi))) = q11EdgeS002G003082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082F02.l.lo = N3.frac (873479468471) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873479468471 : Int) * 549755813888 = (873479468471 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.lo) = q11EdgeS002G003082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082F02.l.hi = N3.frac (1746958936967) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1746958936967 : Int) * 1099511627776 = (1746958936967 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F02LogValue.hi) = q11EdgeS002G003082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082F02.a.lo = N3.frac (847136069289) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847136069289 : Int) * 549755813888 = (847136069289 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082F02AtanValue.lo = q11EdgeS002G003082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082F02.a.hi = N3.frac (423568034645) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423568034645 : Int) * 274877906944 = (423568034645 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G003082F02AtanValue.hi = q11EdgeS002G003082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082F02_exact : edge (q11EdgeS002G003082X + frequencyEdge 2) q11EdgeS002G003082Y = q11EdgeS002G003082F02 := by
  rw [q11EdgeS002G003082F02U_exact]
  exact q11EdgeS002G003082F02AtU_exact

end Li2Lean.P0.Q11Data
end
