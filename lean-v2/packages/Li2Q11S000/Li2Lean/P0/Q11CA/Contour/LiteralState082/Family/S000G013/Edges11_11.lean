/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082F02U : Rat := ((61333149338262134581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082F02LogArgument : Rat := ((3761843063337170564106572829294556045561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082F02AtanArgument : Rat := ((61333149338262134581 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082F02U_exact : q11EdgeS000G013082X + frequencyEdge 2 = q11EdgeS000G013082F02U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 2 + (5 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (61333149338262134581 : Int) * 12501340258005845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G013082X + frequencyEdge 2) = N3.frac (61333149338262134581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082F02U = N3.frac (61333149338262134581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61333149338262134581 : Int) * 12501340258005845000 = (61333149338262134581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X + frequencyEdge 2) = q11EdgeS000G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082F02LogArgument_exact : q11EdgeS000G013082F02U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082F02LogArgument := by
  have hBridge1 : q11EdgeS000G013082F02U = N3.frac (61333149338262134581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61333149338262134581 : Int) * (61333149338262134581 : Int) * (156283508246437647231616054164025000000 : Int) = (3761755207749564917050322829294556045561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082F02U * q11EdgeS000G013082F02U) = N3.frac (3761755207749564917050322829294556045561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02U ^ 2) = (q11EdgeS000G013082F02U * q11EdgeS000G013082F02U) := pow_two q11EdgeS000G013082F02U
  have hBridge8 : (q11EdgeS000G013082F02U ^ 2) = N3.frac (3761755207749564917050322829294556045561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3761755207749564917050322829294556045561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082F02U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082F02LogArgument = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 = (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082F02U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082F02AtanArgument_exact : q11EdgeS000G013082F02U / q11EdgeS000G013082Y = q11EdgeS000G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G013082F02U = N3.frac (61333149338262134581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61333149338262134581 : Int) * 2500268051601169 * (296404432500000000 : Int) = (61333149338262134581 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082F02U / q11EdgeS000G013082Y) = N3.frac (61333149338262134581) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082F02AtanArgument = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61333149338262134581 : Int) * 296404432500000000 = (61333149338262134581 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082F02U / q11EdgeS000G013082Y) = q11EdgeS000G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082F02LogK : Int := 5
def q11EdgeS000G013082F02LogDown : Rat := ((827060672543 : Rat) / 1099511627776)
def q11EdgeS000G013082F02LogUp : Rat := ((25845646017 : Rat) / 34359738368)
def q11EdgeS000G013082F02LogY : Rat := ((-272450955233 : Rat) / 1926572300319)
theorem q11EdgeS000G013082F02LogK_exact : logRed q11EdgeS000G013082F02LogArgument = q11EdgeS000G013082F02LogK := by
  have hBridge1 : q11EdgeS000G013082F02LogArgument = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (60900624147032261690246597366946412041 : Int) * 3761843063337170564106572829294556045561 + (-1465916609314659504811597035118560615611 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082F02LogArgument.num = (3761843063337170564106572829294556045561 : Int) ∧ q11EdgeS000G013082F02LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (60900624147032261690246597366946412041) (-1465916609314659504811597035118560615611) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3761843063337170564106572829294556045561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3761843063337170564106572829294556045561 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3761843063337170564106572829294556045561 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5001072263886004711411713733248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3761843063337170564106572829294556045561 : Int) * 1 * (5001072263886004711411713733248800000000 : Int) = (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082F02LogArgument / pow2z (5 : Int)) = N3.frac (3761843063337170564106572829294556045561) (5001072263886004711411713733248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5001072263886004711411713733248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001072263886004711411713733248799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3761843063337170564106572829294556045561 : Int) * 3 ≤ (4 : Int) * 5001072263886004711411713733248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8718759865532507153327136445111531863317 rfl
  have hBridge42 : (q11EdgeS000G013082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5001072263886004711411713733248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001072263886004711411713733248799999999 rfl
  have hInt45 : (2 : Int) * 5001072263886004711411713733248800000000 ≤ (3761843063337170564106572829294556045561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1283384662239502269496291021386068136683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 126 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3761843063337170564106572829294556045561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G013082F02LogDown_exact : rdn (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK) = q11EdgeS000G013082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogArgument = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5001072263886004711411713733248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3761843063337170564106572829294556045561 : Int) * 1 * (5001072263886004711411713733248800000000 : Int) = (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK) = N3.frac (3761843063337170564106572829294556045561) (5001072263886004711411713733248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5001072263886004711411713733248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827060672543 : Int) * 5001072263886004711411713733248800000000 ≤ (3761843063337170564106572829294556045561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2004046361531463489409267082338329102336 rfl
  have hInt18 : (3761843063337170564106572829294556045561 : Int) * 1099511627776 < ((827060672543 : Int)+1) * 5001072263886004711411713733248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2997025902354541222002446650910470897663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK)) = N3.frac (827060672543) 1099511627776 := root129_rdn_cert (827060672543 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F02LogDown = N3.frac (827060672543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827060672543 : Int) * 1099511627776 = (827060672543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK)) = q11EdgeS000G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F02LogUp_exact : rup (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK) = q11EdgeS000G013082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogArgument = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5001072263886004711411713733248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3761843063337170564106572829294556045561 : Int) * 1 * (5001072263886004711411713733248800000000 : Int) = (3761843063337170564106572829294556045561 : Int) * 156283508246437647231616054164025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK) = N3.frac (3761843063337170564106572829294556045561) (5001072263886004711411713733248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5001072263886004711411713733248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827060672544 : Int)-1) * 5001072263886004711411713733248800000000 < (3761843063337170564106572829294556045561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004046361531463489409267082338329102335 rfl
  have hInt18 : (3761843063337170564106572829294556045561 : Int) * 1099511627776 ≤ (827060672544 : Int) * 5001072263886004711411713733248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2997025902354541222002446650910470897664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK)) = N3.frac (827060672544) 1099511627776 := root129_rup_cert (827060672544 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F02LogUp = N3.frac (25845646017) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827060672544 : Int) * 34359738368 = (25845646017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082F02LogArgument / pow2z q11EdgeS000G013082F02LogK)) = q11EdgeS000G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F02LogY_exact : logCoordinate q11EdgeS000G013082F02LogDown = q11EdgeS000G013082F02LogY := by
  have hBridge1 : q11EdgeS000G013082F02LogDown = N3.frac (827060672543) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827060672543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272450955233 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082F02LogDown - (1 : Rat)) = N3.frac (-272450955233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827060672543 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926572300319 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082F02LogDown + (1 : Rat)) = N3.frac (1926572300319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272450955233 : Int) * 1099511627776 * (1926572300319 : Int) = (-272450955233 : Int) * 1099511627776 * (1926572300319 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082F02LogDown - (1 : Rat)) / (q11EdgeS000G013082F02LogDown + (1 : Rat))) = N3.frac (-272450955233) (1926572300319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082F02LogDown = ((q11EdgeS000G013082F02LogDown - (1 : Rat)) / (q11EdgeS000G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082F02LogDown = N3.frac (-272450955233) (1926572300319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt23 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272450955233 : Int) * 1926572300319 = (-272450955233 : Int) * 1926572300319 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082F02LogDown = q11EdgeS000G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082F02LogH0 : Rat := ((10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796 : Rat) / 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755)
def q11EdgeS000G013082F02LogH1 : Rat := ((913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969 : Rat) / 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955)
def q11EdgeS000G013082F02LogH2 : Rat := ((147943363982997242743133199136773262503655745028159461743350626263871380256 : Rat) / 729136495235138349699672276494956098574250148373647249058192426153658371155)
def q11EdgeS000G013082F02LogH3 : Rat := ((5701410571530567283382906940525063607622394653845 : Rat) / 39288749704160571513383794092314735332176647177271)
def q11EdgeS000G013082F02LogH4 : Rat := ((512303145913422739917012 : Rat) / 4536498790213430489168819)
def q11EdgeS000G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F02LogP1 : Rat := ((74229523007374170084289 : Rat) / 3711680828356443127501761)
def q11EdgeS000G013082F02LogP2 : Rat := ((5510022085902291255809662912726022837364635521 : Rat) / 13776574571588771829368343383019452648945058101121)
def q11EdgeS000G013082F02LogP3 : Rat := ((409006311196623944555454607510915474526761004870059396258520333429569 : Rat) / 51134247717788923225691302507438479640272088327502534349535572743243574081)
def q11EdgeS000G013082F02LogP4 : Rat := ((30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441 : Rat) / 189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641)
def q11EdgeS000G013082F02LogP5 : Rat := ((2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449 : Rat) / 704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801)
def q11EdgeS000G013082F02LogP6 : Rat := ((167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761 : Rat) / 2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561)
theorem q11EdgeS000G013082F02LogH6_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 6 0 = q11EdgeS000G013082F02LogH6 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082F02LogH5_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 5 1 = q11EdgeS000G013082F02LogH5 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711680828356443127501761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH6)) = q11EdgeS000G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 5 0 q11EdgeS000G013082F02LogH6 q11EdgeS000G013082F02LogH5 q11EdgeS000G013082F02LogH6_exact hBridge32
theorem q11EdgeS000G013082F02LogH4_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 4 2 = q11EdgeS000G013082F02LogH4 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH4 = N3.frac (512303145913422739917012) (4536498790213430489168819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40828489111920874402519371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (1 : Int) * (40828489111920874402519371 : Int) = (74229523007374170084289 : Int) * 3711680828356443127501761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH5) = N3.frac (74229523007374170084289) (40828489111920874402519371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40828489111920874402519371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4536498790213430489168819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40828489111920874402519371 + (74229523007374170084289 : Int) * 9) * (4536498790213430489168819 : Int) = (512303145913422739917012 : Int) * 9 * 40828489111920874402519371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH5)) = N3.frac (512303145913422739917012) (4536498790213430489168819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4536498790213430489168819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4536498790213430489168819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (512303145913422739917012 : Int) * 4536498790213430489168819 = (512303145913422739917012 : Int) * 4536498790213430489168819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH5)) = q11EdgeS000G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 4 1 q11EdgeS000G013082F02LogH5 q11EdgeS000G013082F02LogH4 q11EdgeS000G013082F02LogH5_exact hBridge32
theorem q11EdgeS000G013082F02LogH3_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 3 3 = q11EdgeS000G013082F02LogH3 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH3 = N3.frac (5701410571530567283382906940525063607622394653845) (39288749704160571513383794092314735332176647177271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH4 = N3.frac (512303145913422739917012) (4536498790213430489168819) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4536498790213430489168819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5612678529165795930483399156044962190310949596753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (512303145913422739917012 : Int) * (5612678529165795930483399156044962190310949596753 : Int) = (12676006052110193271358254925728773901635008156 : Int) * 3711680828356443127501761 * 4536498790213430489168819 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH4) = N3.frac (12676006052110193271358254925728773901635008156) (5612678529165795930483399156044962190310949596753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5612678529165795930483399156044962190310949596753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39288749704160571513383794092314735332176647177271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5612678529165795930483399156044962190310949596753 + (12676006052110193271358254925728773901635008156 : Int) * 7) * (39288749704160571513383794092314735332176647177271 : Int) = (5701410571530567283382906940525063607622394653845 : Int) * 7 * 5612678529165795930483399156044962190310949596753 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH4)) = N3.frac (5701410571530567283382906940525063607622394653845) (39288749704160571513383794092314735332176647177271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39288749704160571513383794092314735332176647177271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39288749704160571513383794092314735332176647177271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5701410571530567283382906940525063607622394653845 : Int) * 39288749704160571513383794092314735332176647177271 = (5701410571530567283382906940525063607622394653845 : Int) * 39288749704160571513383794092314735332176647177271 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH4)) = q11EdgeS000G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 3 2 q11EdgeS000G013082F02LogH4 q11EdgeS000G013082F02LogH3 q11EdgeS000G013082F02LogH4_exact hBridge32
theorem q11EdgeS000G013082F02LogH2_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 2 4 = q11EdgeS000G013082F02LogH2 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH2 = N3.frac (147943363982997242743133199136773262503655745028159461743350626263871380256) (729136495235138349699672276494956098574250148373647249058192426153658371155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH3 = N3.frac (5701410571530567283382906940525063607622394653845) (39288749704160571513383794092314735332176647177271) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39288749704160571513383794092314735332176647177271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145827299047027669939934455298991219714850029674729449811638485230731674231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (5701410571530567283382906940525063607622394653845 : Int) * (145827299047027669939934455298991219714850029674729449811638485230731674231 : Int) = (423212987193914560639748767556408557761143070686002386342428206627941205 : Int) * 3711680828356443127501761 * 39288749704160571513383794092314735332176647177271 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH3) = N3.frac (423212987193914560639748767556408557761143070686002386342428206627941205) (145827299047027669939934455298991219714850029674729449811638485230731674231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145827299047027669939934455298991219714850029674729449811638485230731674231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (729136495235138349699672276494956098574250148373647249058192426153658371155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145827299047027669939934455298991219714850029674729449811638485230731674231 + (423212987193914560639748767556408557761143070686002386342428206627941205 : Int) * 5) * (729136495235138349699672276494956098574250148373647249058192426153658371155 : Int) = (147943363982997242743133199136773262503655745028159461743350626263871380256 : Int) * 5 * 145827299047027669939934455298991219714850029674729449811638485230731674231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH3)) = N3.frac (147943363982997242743133199136773262503655745028159461743350626263871380256) (729136495235138349699672276494956098574250148373647249058192426153658371155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (729136495235138349699672276494956098574250148373647249058192426153658371155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (729136495235138349699672276494956098574250148373647249058192426153658371155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147943363982997242743133199136773262503655745028159461743350626263871380256 : Int) * 729136495235138349699672276494956098574250148373647249058192426153658371155 = (147943363982997242743133199136773262503655745028159461743350626263871380256 : Int) * 729136495235138349699672276494956098574250148373647249058192426153658371155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH3)) = q11EdgeS000G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 2 3 q11EdgeS000G013082F02LogH3 q11EdgeS000G013082F02LogH2 q11EdgeS000G013082F02LogH3_exact hBridge32
theorem q11EdgeS000G013082F02LogH1_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 1 5 = q11EdgeS000G013082F02LogH1 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH1 = N3.frac (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969) (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH2 = N3.frac (147943363982997242743133199136773262503655745028159461743350626263871380256) (729136495235138349699672276494956098574250148373647249058192426153658371155) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (729136495235138349699672276494956098574250148373647249058192426153658371155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (147943363982997242743133199136773262503655745028159461743350626263871380256 : Int) * (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) = (10981765340564224967990485881668676171454525220845963021630607160000941448316031241297842290397984 : Int) * 3711680828356443127501761 * 729136495235138349699672276494956098574250148373647249058192426153658371155 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH2) = N3.frac (10981765340564224967990485881668676171454525220845963021630607160000941448316031241297842290397984) (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 + (10981765340564224967990485881668676171454525220845963021630607160000941448316031241297842290397984 : Int) * 3) * (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) = (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969 : Int) * 3 * 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH2)) = N3.frac (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969) (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969 : Int) * 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 = (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969 : Int) * 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH2)) = q11EdgeS000G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 1 4 q11EdgeS000G013082F02LogH2 q11EdgeS000G013082F02LogH1 q11EdgeS000G013082F02LogH2_exact hBridge32
theorem q11EdgeS000G013082F02LogH0_exact : hsum (q11EdgeS000G013082F02LogY ^ 2) 0 6 = q11EdgeS000G013082F02LogH0 := by
  have hBridge1 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt2 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge6 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge8 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F02LogH0 = N3.frac (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796) (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F02LogH1 = N3.frac (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969) (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955) := rfl
  have hInt19 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74229523007374170084289 : Int) * (913089082213654910716363391608232856295604666162357131790785608172233971101094690769131368841765969 : Int) * (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) = (67778167035960662303434076137405371996617517762981708733852842286586407308959014383529113259430526212913986303924341761041 : Int) * 3711680828356443127501761 * 2706321950619272057245118717179692540372450422824533506307465003036699088958335978583500579654103955 := rfl
  have hBridge23 : ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH1) = N3.frac (67778167035960662303434076137405371996617517762981708733852842286586407308959014383529113259430526212913986303924341761041) (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 + (67778167035960662303434076137405371996617517762981708733852842286586407308959014383529113259430526212913986303924341761041 : Int) * 1) * (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) = (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796 : Int) * 1 * 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH1)) = N3.frac (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796) (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796 : Int) * 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 = (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796 : Int) * 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F02LogY ^ 2) * q11EdgeS000G013082F02LogH1)) = q11EdgeS000G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 0 5 q11EdgeS000G013082F02LogH1 q11EdgeS000G013082F02LogH0 q11EdgeS000G013082F02LogH1_exact hBridge32
theorem q11EdgeS000G013082F02LogP0_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F02LogP0 := by
  have hBridge1 : q11EdgeS000G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082F02LogP1_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F02LogP1 := by
  have hBridge1 : q11EdgeS000G013082F02LogP1 = N3.frac (74229523007374170084289) (3711680828356443127501761) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74229523007374170084289 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP0 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74229523007374170084289 : Int) * 3711680828356443127501761 = (74229523007374170084289 : Int) * 3711680828356443127501761 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP0 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 0 q11EdgeS000G013082F02LogP0 q11EdgeS000G013082F02LogP1 q11EdgeS000G013082F02LogP0_exact hBridge19
theorem q11EdgeS000G013082F02LogP2_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F02LogP2 := by
  have hBridge1 : q11EdgeS000G013082F02LogP2 = N3.frac (5510022085902291255809662912726022837364635521) (13776574571588771829368343383019452648945058101121) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP1 = N3.frac (74229523007374170084289) (3711680828356443127501761) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13776574571588771829368343383019452648945058101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74229523007374170084289 : Int) * (74229523007374170084289 : Int) * (13776574571588771829368343383019452648945058101121 : Int) = (5510022085902291255809662912726022837364635521 : Int) * 3711680828356443127501761 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP1 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (5510022085902291255809662912726022837364635521) (13776574571588771829368343383019452648945058101121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13776574571588771829368343383019452648945058101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13776574571588771829368343383019452648945058101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5510022085902291255809662912726022837364635521 : Int) * 13776574571588771829368343383019452648945058101121 = (5510022085902291255809662912726022837364635521 : Int) * 13776574571588771829368343383019452648945058101121 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP1 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 1 q11EdgeS000G013082F02LogP1 q11EdgeS000G013082F02LogP2 q11EdgeS000G013082F02LogP1_exact hBridge19
theorem q11EdgeS000G013082F02LogP3_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F02LogP3 := by
  have hBridge1 : q11EdgeS000G013082F02LogP3 = N3.frac (409006311196623944555454607510915474526761004870059396258520333429569) (51134247717788923225691302507438479640272088327502534349535572743243574081) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP2 = N3.frac (5510022085902291255809662912726022837364635521) (13776574571588771829368343383019452648945058101121) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (13776574571588771829368343383019452648945058101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51134247717788923225691302507438479640272088327502534349535572743243574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5510022085902291255809662912726022837364635521 : Int) * (74229523007374170084289 : Int) * (51134247717788923225691302507438479640272088327502534349535572743243574081 : Int) = (409006311196623944555454607510915474526761004870059396258520333429569 : Int) * 13776574571588771829368343383019452648945058101121 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP2 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (409006311196623944555454607510915474526761004870059396258520333429569) (51134247717788923225691302507438479640272088327502534349535572743243574081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51134247717788923225691302507438479640272088327502534349535572743243574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51134247717788923225691302507438479640272088327502534349535572743243574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409006311196623944555454607510915474526761004870059396258520333429569 : Int) * 51134247717788923225691302507438479640272088327502534349535572743243574081 = (409006311196623944555454607510915474526761004870059396258520333429569 : Int) * 51134247717788923225691302507438479640272088327502534349535572743243574081 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP2 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 2 q11EdgeS000G013082F02LogP2 q11EdgeS000G013082F02LogP3 q11EdgeS000G013082F02LogP2_exact hBridge19
theorem q11EdgeS000G013082F02LogP4_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F02LogP4 := by
  have hBridge1 : q11EdgeS000G013082F02LogP4 = N3.frac (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441) (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP3 = N3.frac (409006311196623944555454607510915474526761004870059396258520333429569) (51134247717788923225691302507438479640272088327502534349535572743243574081) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (51134247717788923225691302507438479640272088327502534349535572743243574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409006311196623944555454607510915474526761004870059396258520333429569 : Int) * (74229523007374170084289 : Int) * (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 : Int) = (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441 : Int) * 51134247717788923225691302507438479640272088327502534349535572743243574081 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP3 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441) (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441 : Int) * 189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 = (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441 : Int) * 189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP3 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 3 q11EdgeS000G013082F02LogP3 q11EdgeS000G013082F02LogP4 q11EdgeS000G013082F02LogP3_exact hBridge19
theorem q11EdgeS000G013082F02LogP5_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F02LogP5 := by
  have hBridge1 : q11EdgeS000G013082F02LogP5 = N3.frac (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449) (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP4 = N3.frac (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441) (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30360343387131036719041383921362205333143601103783745597606753273877990303987745217174941441 : Int) * (74229523007374170084289 : Int) * (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 : Int) = (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449 : Int) * 189794006926546352066540793152861554779366653029252999143640402810365910134740445251310430261456641 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP4 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449) (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449 : Int) * 704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 = (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449 : Int) * 704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP4 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 4 q11EdgeS000G013082F02LogP4 q11EdgeS000G013082F02LogP5 q11EdgeS000G013082F02LogP4_exact hBridge19
theorem q11EdgeS000G013082F02LogP6_exact : (q11EdgeS000G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F02LogP6 := by
  have hBridge1 : q11EdgeS000G013082F02LogP6 = N3.frac (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761) (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561) := rfl
  have hBridge2 : q11EdgeS000G013082F02LogP5 = N3.frac (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449) (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801) := rfl
  have hBridge3 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hInt4 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge8 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge10 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge9.trans hBridge8
  have hInt11 : (704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253633807966823530104050006542927368189976343485347405140529213808983504929943811778286546599320637536437609120449 : Int) * (74229523007374170084289 : Int) * (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 : Int) = (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761 : Int) * 704454776846212068628706713975901442756572712528018691555871253916930989756465572572632450951746532912830553491375152644801 * 3711680828356443127501761 := rfl
  have hBridge15 : (q11EdgeS000G013082F02LogP5 * (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761) (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761 : Int) * 2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 = (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761 : Int) * 2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 := rfl
  have hBridge19 : (q11EdgeS000G013082F02LogP5 * (q11EdgeS000G013082F02LogY ^ 2)) = q11EdgeS000G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02LogY ^ 2) 5 q11EdgeS000G013082F02LogP5 q11EdgeS000G013082F02LogP6 q11EdgeS000G013082F02LogP5_exact hBridge19
def q11EdgeS000G013082F02LogPositive : QI := ⟨((3497538323297 : Rat) / 1099511627776), ((874384580835 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082F02LogPositive_exact : logPos q11EdgeS000G013082F02LogArgument q11EdgeS000G013082F02LogK = q11EdgeS000G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082F02LogArgument q11EdgeS000G013082F02LogK q11EdgeS000G013082F02LogDown q11EdgeS000G013082F02LogUp q11EdgeS000G013082F02LogY q11EdgeS000G013082F02LogH0 q11EdgeS000G013082F02LogP6 q11EdgeS000G013082F02LogPositive
    q11EdgeS000G013082F02LogDown_exact q11EdgeS000G013082F02LogUp_exact q11EdgeS000G013082F02LogY_exact q11EdgeS000G013082F02LogH0_exact q11EdgeS000G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02LogDown = N3.frac (827060672543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F02LogUp = N3.frac (25845646017) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G013082F02LogY = N3.frac (-272450955233) (1926572300319) := rfl
  have hBridge7 : q11EdgeS000G013082F02LogH0 = N3.frac (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796) (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755) := rfl
  have hBridge8 : q11EdgeS000G013082F02LogP6 = N3.frac (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761) (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827060672543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827060672542 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926572300319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926572300318 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272450955233 : Int) * 1 < (0 : Int) * 1926572300319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272450955232 rfl
  have hBridge16 : q11EdgeS000G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082F02LogY) = N3.frac (272450955233) (1926572300319) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272450955233) (1926572300319))
  have hInt18 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272450955233 : Int) * (10112781466509725344601659442090074092784783974181026014252757759250232001984486623289584432386186643673645952755014481325796 : Int) * (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) = (-2755236970613153268621192214874394532606960266853170546447186524212278350817539332162357903383222652623111036135948083467961160484090468 : Int) * 1926572300319 * 10045003299473764682298225365952668720788166456418044305518904916963645594675527608906055319126756117460731966451090139564755 := rfl
  have hBridge22 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0) = N3.frac (-2755236970613153268621192214874394532606960266853170546447186524212278350817539332162357903383222652623111036135948083467961160484090468) (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2755236970613153268621192214874394532606960266853170546447186524212278350817539332162357903383222652623111036135948083467961160484090468 : Int) * (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) = (-5510473941226306537242384429748789065213920533706341092894373048424556701635078664324715806766445305246222072271896166935922320968180936 : Int) * 1 * 19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) = N3.frac (-5510473941226306537242384429748789065213920533706341092894373048424556701635078664324715806766445305246222072271896166935922320968180936) (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5037430343998420204774595844708461010302270346040000302798304873276510450485912158920761315360456732648905248679946027152047103064428304255496475488833523564959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272450955233 : Int) * (167286162598669589472451023464531348530076247070383778163073491799207442430301736360398646516925964302701965836283588157183531037483525761 : Int) * (5037430343998420204774595844708461010302270346040000302798304873276510450485912158920761315360456732648905248679946027152047103064428304255496475488833523564959 : Int) = (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 1926572300319 * 2614711289664201703394009921831520075959783830489428951548912562343187090927465051228495273195076426926555452131422650435762663864429076698934994561 := rfl
  have hBridge32 : ((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) = N3.frac (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313) (5037430343998420204774595844708461010302270346040000302798304873276510450485912158920761315360456732648905248679946027152047103064428304255496475488833523564959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926572300319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272450955233 : Int) * (-272450955233 : Int) * (3711680828356443127501761 : Int) = (74229523007374170084289 : Int) * 1926572300319 * 1926572300319 := rfl
  have hBridge37 : (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) = N3.frac (74229523007374170084289) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082F02LogY ^ 2) = (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogY) := pow_two q11EdgeS000G013082F02LogY
  have hBridge39 : (q11EdgeS000G013082F02LogY ^ 2) = N3.frac (74229523007374170084289) (3711680828356443127501761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711680828356443127501761 - (74229523007374170084289 : Int) * 1) * (3711680828356443127501761 : Int) = (3637451305349068957417472 : Int) * 1 * 3711680828356443127501761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2)) = N3.frac (3637451305349068957417472) (3711680828356443127501761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5037430343998420204774595844708461010302270346040000302798304873276510450485912158920761315360456732648905248679946027152047103064428304255496475488833523564959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711680828356443127501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4936687292828405554887444124313414052386365199866681616134725374492308268510128839904269501876598870003580448838074004040668602097604719712188761615886574419968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637451305349068957417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 3711680828356443127501761 * (4936687292828405554887444124313414052386365199866681616134725374492308268510128839904269501876598870003580448838074004040668602097604719712188761615886574419968 : Int) = (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 5037430343998420204774595844708461010302270346040000302798304873276510450485912158920761315360456732648905248679946027152047103064428304255496475488833523564959 * (3637451305349068957417472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))) = N3.frac (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313) (4936687292828405554887444124313414052386365199866681616134725374492308268510128839904269501876598870003580448838074004040668602097604719712188761615886574419968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4936687292828405554887444124313414052386365199866681616134725374492308268510128839904269501876598870003580448838074004040668602097604719712188761615886574419968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * (2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 : Int) = (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 1 * 4936687292828405554887444124313414052386365199866681616134725374492308268510128839904269501876598870003580448838074004040668602097604719712188761615886574419968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2)))) = N3.frac (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313) (2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G013082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25845646017 : Int) * 1099511627776 - (827060672543 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827060672543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827060672543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827060672543 : Int) = (1 : Int) * 1099511627776 * (827060672543 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) / q11EdgeS000G013082F02LogDown) = N3.frac (1) (827060672543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5510473941226306537242384429748789065213920533706341092894373048424556701635078664324715806766445305246222072271896166935922320968180936 : Int) * 2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 - (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845) * (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) = (-38656441218674803685962993960604028450532218186186898162037140557875084619172805391296965152308354063497361229775695651256740013618669646151490156914177369171671 : Int) * 19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 * 2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) = N3.frac (-38656441218674803685962993960604028450532218186186898162037140557875084619172805391296965152308354063497361229775695651256740013618669646151490156914177369171671) (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38656441218674803685962993960604028450532218186186898162037140557875084619172805391296965152308354063497361229775695651256740013618669646151490156914177369171671 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120) * (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Int) = (8236847964319543460014035388417611174857121140465343586640200856796046097689157610737725528312883116903352270211902595353102031685311880575923153581109548501594327157177202629 : Int) * 135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogK : Rat) * L2.lo)) = N3.frac (8236847964319543460014035388417611174857121140465343586640200856796046097689157610737725528312883116903352270211902595353102031685311880575923153581109548501594327157177202629) (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5510473941226306537242384429748789065213920533706341092894373048424556701635078664324715806766445305246222072271896166935922320968180936 : Int) * 2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 + (45577274797270487266717241880720063001692923944649778144436938887874859522458563095809139996216787277010809355002395284105419182058290122085213257313 : Int) * 19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845) * (19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160 : Int) = (-5522348744808757636894748623037875977664715893714382361160809280283860191643795834832360458824192666273359232757786660315210933195296219446439749069257701552463 : Int) * 19352425113379115666166192262854908560285816984655586478782815472816490378230301923905132787338300171556827745759173064986488793807656845 * 2468343646414202777443722062156707026193182599933340808067362687246154134255064419952134750938299435001790224419037002020334301048802359856094380807943287209984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) = N3.frac (-5522348744808757636894748623037875977664715893714382361160809280283860191643795834832360458824192666273359232757786660315210933195296219446439749069257701552463) (19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827060672543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5522348744808757636894748623037875977664715893714382361160809280283860191643795834832360458824192666273359232757786660315210933195296219446439749069257701552463 : Int) * 827060672543 + (1 : Int) * 19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160) * (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) = (-38656441213497157217171450490924685025957203487702147850401000195870307742292941456052868094075307612480540461724944225425814891065842475616961537947416419375401 : Int) * 19394128650397307537057816202659840920089291856619106349100706828362639626289791871052487328800924132156923191863862158731198079669161398869312992062411542364160 * 827060672543 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) / q11EdgeS000G013082F02LogDown)) = N3.frac (-38656441213497157217171450490924685025957203487702147850401000195870307742292941456052868094075307612480540461724944225425814891065842475616961537947416419375401) (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38656441213497157217171450490924685025957203487702147850401000195870307742292941456052868094075307612480540461724944225425814891065842475616961537947416419375401 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120) * (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Int) = (8236847964418299229161342554945230521253987715049881946164722981601238007461999801942498276213906775016901651936427737459280647908991658600408179974145086197606746947868280891 : Int) * 135758900552781152759404713418618886440625042996333744443704947798538477384028543097367411301606468925098462343047035111118386557684129792085190944436880796549120 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) / q11EdgeS000G013082F02LogDown)) + ((q11EdgeS000G013082F02LogK : Rat) * L2.hi)) = N3.frac (8236847964418299229161342554945230521253987715049881946164722981601238007461999801942498276213906775016901651936427737459280647908991658600408179974145086197606746947868280891) (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497538323297 : Int) * 2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 ≤ (8236847964319543460014035388417611174857121140465343586640200856796046097689157610737725528312883116903352270211902595353102031685311880575923153581109548501594327157177202629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730010972588217901085672341988213024174914117708019671747615282929642071655821736771104769462610311605953412883738102014494441248061767321388040616645170995388663889976623104 rfl
  have hInt115 : (8236847964319543460014035388417611174857121140465343586640200856796046097689157610737725528312883116903352270211902595353102031685311880575923153581109548501594327157177202629 : Int) * 1099511627776 < ((3497538323297 : Int)+1) * 2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859384561026534921016010576915498036170259584462042287398978722627198393585201195231294890678504284285969773285829675831238944938235263930236847697351731404611336110023376895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogK : Rat) * L2.lo))) = N3.frac (3497538323297) 1099511627776 := root129_rdn_cert (3497538323297 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497538323340 : Int)-1) * 2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 < (8236847964418299229161342554945230521253987715049881946164722981601238007461999801942498276213906775016901651936427737459280647908991658600408179974145086197606746947868280891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558515048195181568668038966960316417008701228885452220673450659946182581063173177489328712650587425036204611564058783595047073699471408297968733386799618570773335702205628415 rfl
  have hInt119 : (8236847964418299229161342554945230521253987715049881946164722981601238007461999801942498276213906775016901651936427737459280647908991658600408179974145086197606746947868280891 : Int) * 1099511627776 ≤ (3497538323340 : Int) * 2589395533614752822101682918903711060345173702170061959146594005556840465241022932002399660141114595891923186169567777845733386186297031251624888313996902400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030880485419571253433643951943394643336472473284609738473143345610657884177849754513070947490527170855718574605508994250686312486825622953656154927197283829226664297794371584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) / q11EdgeS000G013082F02LogDown)) + ((q11EdgeS000G013082F02LogK : Rat) * L2.hi))) = N3.frac (3497538323340) 1099511627776 := root129_rup_cert (3497538323340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082F02LogPositive.lo = N3.frac (3497538323297) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G013082F02LogPositive.hi = N3.frac (874384580835) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497538323297 : Int) * 1099511627776 = (3497538323297 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogK : Rat) * L2.lo))) = q11EdgeS000G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497538323340 : Int) * 274877906944 = (874384580835 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082F02LogY * q11EdgeS000G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F02LogY) * q11EdgeS000G013082F02LogP6) / ((1 : Rat) - (q11EdgeS000G013082F02LogY ^ 2))))) + ((q11EdgeS000G013082F02LogUp - q11EdgeS000G013082F02LogDown) / q11EdgeS000G013082F02LogDown)) + ((q11EdgeS000G013082F02LogK : Rat) * L2.hi))) = q11EdgeS000G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082F02LogValue : QI := ⟨((3497538323297 : Rat) / 1099511627776), ((874384580835 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082F02LogValue_exact : logI q11EdgeS000G013082F02LogArgument = q11EdgeS000G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082F02LogArgument q11EdgeS000G013082F02LogK q11EdgeS000G013082F02LogPositive q11EdgeS000G013082F02LogValue q11EdgeS000G013082F02LogK_exact q11EdgeS000G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02LogArgument = N3.frac (3761843063337170564106572829294556045561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (3761843063337170564106572829294556045561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3761843063337170564106572829294556045560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F02LogPositive.lo = N3.frac (3497538323297) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082F02LogPositive.hi = N3.frac (874384580835) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G013082F02LogValue.lo = N3.frac (3497538323297) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082F02LogValue.hi = N3.frac (874384580835) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497538323297 : Int) * 1099511627776 = (3497538323297 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082F02LogPositive.lo = q11EdgeS000G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874384580835 : Int) * 274877906944 = (874384580835 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G013082F02LogPositive.hi = q11EdgeS000G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082F02AtanMagnitude : Rat := ((61333149338262134581 : Rat) / 296404432500000000)
def q11EdgeS000G013082F02AtanReduced : Rat := ((296404432500000000 : Rat) / 61333149338262134581)
def q11EdgeS000G013082F02AtanRatio : Rat := ((296404432500000000 : Rat) / 61333149338262134581)
def q11EdgeS000G013082F02AtanDown : Rat := ((2656802427 : Rat) / 549755813888)
def q11EdgeS000G013082F02AtanUp : Rat := ((5313604855 : Rat) / 1099511627776)
def q11EdgeS000G013082F02AtanIndex : Nat := 0
theorem q11EdgeS000G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082F02AtanArgument = q11EdgeS000G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082F02AtanArgument = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (61333149338262134581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61333149338262134581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082F02AtanMagnitude = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61333149338262134581 : Int) * 296404432500000000 = (61333149338262134581 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082F02AtanArgument = q11EdgeS000G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082F02AtanMagnitude = q11EdgeS000G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G013082F02AtanMagnitude = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (61333149338262134581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61036744905762134580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (61333149338262134581 : Int) = (296404432500000000 : Int) * 1 * (61333149338262134581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082F02AtanMagnitude) = N3.frac (296404432500000000) (61333149338262134581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082F02AtanReduced = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hInt14 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 61333149338262134581 = (296404432500000000 : Int) * 61333149338262134581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082F02AtanMagnitude) = q11EdgeS000G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082F02AtanIndex_exact : atIdx q11EdgeS000G013082F02AtanReduced = q11EdgeS000G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G013082F02AtanReduced = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (61333149338262134581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61333149338262134580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 61333149338262134581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58961913878262134580 rfl
  have hBridge13 : q11EdgeS000G013082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082F02AtanIndex]
theorem q11EdgeS000G013082F02AtanRatio_exact : (q11EdgeS000G013082F02AtanReduced - (q11EdgeS000G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082F02AtanReduced * ((q11EdgeS000G013082F02AtanIndex : Rat) / 4)) = q11EdgeS000G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G013082F02AtanReduced = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 61333149338262134581) * (61333149338262134581 : Int) = (296404432500000000 : Int) * 61333149338262134581 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082F02AtanReduced - ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (61333149338262134581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61333149338262134581 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082F02AtanReduced * ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082F02AtanReduced * ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (61333149338262134581 : Int) = (296404432500000000 : Int) * 61333149338262134581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F02AtanReduced - ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F02AtanReduced * ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (61333149338262134581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082F02AtanRatio = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hInt35 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61333149338262134581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 61333149338262134581 = (296404432500000000 : Int) * 61333149338262134581 := rfl
  have hBridge38 : ((q11EdgeS000G013082F02AtanReduced - ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F02AtanReduced * ((q11EdgeS000G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082F02AtanDown_exact : rdn q11EdgeS000G013082F02AtanRatio = q11EdgeS000G013082F02AtanDown := by
  have hBridge1 : q11EdgeS000G013082F02AtanRatio = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hInt2 : 0 < (61333149338262134581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5313604854 : Int) * 61333149338262134581 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23199950885997143826 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((5313604854 : Int)+1) * 61333149338262134581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38133198452264990754 rfl
  have hBridge5 : (rdn q11EdgeS000G013082F02AtanRatio) = N3.frac (5313604854) 1099511627776 := root129_rdn_cert (5313604854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5313604854 : Int) * 549755813888 = (2656802427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082F02AtanRatio) = q11EdgeS000G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082F02AtanUp_exact : rup q11EdgeS000G013082F02AtanRatio = q11EdgeS000G013082F02AtanUp := by
  have hBridge1 : q11EdgeS000G013082F02AtanRatio = N3.frac (296404432500000000) (61333149338262134581) := rfl
  have hInt2 : 0 < (61333149338262134581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5313604855 : Int)-1) * 61333149338262134581 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23199950885997143825 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (5313604855 : Int) * 61333149338262134581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38133198452264990755 rfl
  have hBridge5 : (rup q11EdgeS000G013082F02AtanRatio) = N3.frac (5313604855) 1099511627776 := root129_rup_cert (5313604855 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F02AtanUp = N3.frac (5313604855) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5313604855 : Int) * 1099511627776 = (5313604855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082F02AtanRatio) = q11EdgeS000G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082F02AtanH0 : Rat := ((970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G013082F02AtanH1 : Rat := ((3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G013082F02AtanH2 : Rat := ((2125702413675598813870212237574999507014704140965176412120569602293866693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G013082F02AtanH3 : Rat := ((1004764124184555879154287333618321153967435608855 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G013082F02AtanH4 : Rat := ((3324482476548005212629023 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F02AtanP1 : Rat := ((7058599136113090329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G013082F02AtanP2 : Rat := ((49823821764336465093151500910513328241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G013082F02AtanP3 : Rat := ((351686385263597960515179515148134110923220751625659681289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G013082F02AtanP4 : Rat := ((2482413215204368025358089285587909008236937130102581550317543904503008154081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G013082F02AtanP5 : Rat := ((17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G013082F02AtanP6 : Rat := ((123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G013082F02AtanH6_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 6 0 = q11EdgeS000G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082F02AtanH5_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 5 1 = q11EdgeS000G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7058599136113090329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH6)) = q11EdgeS000G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 5 0 q11EdgeS000G013082F02AtanH6 q11EdgeS000G013082F02AtanH5 q11EdgeS000G013082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abd48a2b9b9e64d9 : q11EdgeS000G013082F02AtanH4 = N3.frac (3324482476548005212629023) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanH4_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 4 2 = q11EdgeS000G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH4 = N3.frac (3324482476548005212629023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abd48a2b9b9e64d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7058599136113090329 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-7058599136113090329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH5) = N3.frac (-7058599136113090329) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-7058599136113090329 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324482476548005212629023 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH5)) = N3.frac (3324482476548005212629023) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324482476548005212629023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324482476548005212629023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH5)) = q11EdgeS000G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 4 1 q11EdgeS000G013082F02AtanH5 q11EdgeS000G013082F02AtanH4 q11EdgeS000G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95d150c670c76d15 : q11EdgeS000G013082F02AtanH3 = N3.frac (1004764124184555879154287333618321153967435608855) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanH3_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 3 3 = q11EdgeS000G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH3 = N3.frac (1004764124184555879154287333618321153967435608855) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95d150c670c76d15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH4 = N3.frac (3324482476548005212629023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abd48a2b9b9e64d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7058599136113090329 : Int) * (3324482476548005212629023 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2607354348553872963712696303346006574002063 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH4) = N3.frac (-2607354348553872963712696303346006574002063) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2607354348553872963712696303346006574002063 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004764124184555879154287333618321153967435608855 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH4)) = N3.frac (1004764124184555879154287333618321153967435608855) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004764124184555879154287333618321153967435608855 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004764124184555879154287333618321153967435608855 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH4)) = q11EdgeS000G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 3 2 q11EdgeS000G013082F02AtanH4 q11EdgeS000G013082F02AtanH3 q11EdgeS000G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1569a81d3eabcde : q11EdgeS000G013082F02AtanH2 = N3.frac (2125702413675598813870212237574999507014704140965176412120569602293866693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanH2_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 2 4 = q11EdgeS000G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH2 = N3.frac (2125702413675598813870212237574999507014704140965176412120569602293866693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1569a81d3eabcde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH3 = N3.frac (1004764124184555879154287333618321153967435608855) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95d150c670c76d15
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7058599136113090329 : Int) * (1004764124184555879154287333618321153967435608855 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-7092227178966531938513601264866468047484492660529373897571727263295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH3) = N3.frac (-7092227178966531938513601264866468047484492660529373897571727263295) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-7092227178966531938513601264866468047484492660529373897571727263295 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125702413675598813870212237574999507014704140965176412120569602293866693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH3)) = N3.frac (2125702413675598813870212237574999507014704140965176412120569602293866693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125702413675598813870212237574999507014704140965176412120569602293866693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125702413675598813870212237574999507014704140965176412120569602293866693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH3)) = q11EdgeS000G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 2 3 q11EdgeS000G013082F02AtanH3 q11EdgeS000G013082F02AtanH2 q11EdgeS000G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50ad40426495e505 : q11EdgeS000G013082F02AtanH1 = N3.frac (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanH1_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 1 5 = q11EdgeS000G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH1 = N3.frac (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50ad40426495e505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH2 = N3.frac (2125702413675598813870212237574999507014704140965176412120569602293866693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1569a81d3eabcde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7058599136113090329 : Int) * (2125702413675598813870212237574999507014704140965176412120569602293866693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-15004481220804092757185572485416110320661599445135547127821246700569105861299789786993511997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH2) = N3.frac (-15004481220804092757185572485416110320661599445135547127821246700569105861299789786993511997) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-15004481220804092757185572485416110320661599445135547127821246700569105861299789786993511997 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH2)) = N3.frac (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH2)) = q11EdgeS000G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 1 4 q11EdgeS000G013082F02AtanH2 q11EdgeS000G013082F02AtanH1 q11EdgeS000G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2c88ac95d4c9113 : q11EdgeS000G013082F02AtanH0 = N3.frac (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanH0_exact : hsum (-q11EdgeS000G013082F02AtanDown ^ 2) 0 6 = q11EdgeS000G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge8 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (-7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F02AtanH0 = N3.frac (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e2c88ac95d4c9113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F02AtanH1 = N3.frac (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_50ad40426495e505
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7058599136113090329 : Int) * (3212279239796768766323616556076596736520761613277099423161784579273783427157207552813609345520969 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-7558063822327828848544050730679341063674138947891053121030649653803709214893394305771591144068271069948408353536267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH1) = N3.frac (-7558063822327828848544050730679341063674138947891053121030649653803709214893394305771591144068271069948408353536267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-7558063822327828848544050730679341063674138947891053121030649653803709214893394305771591144068271069948408353536267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH1)) = N3.frac (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F02AtanDown ^ 2)) * q11EdgeS000G013082F02AtanH1)) = q11EdgeS000G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F02AtanDown ^ 2) 0 5 q11EdgeS000G013082F02AtanH1 q11EdgeS000G013082F02AtanH0 q11EdgeS000G013082F02AtanH1_exact hBridge33
theorem q11EdgeS000G013082F02AtanP0_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_519668317e5d1c01 : q11EdgeS000G013082F02AtanP1 = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP1_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP1 = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_519668317e5d1c01
  have hBridge2 : q11EdgeS000G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP0 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7058599136113090329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (7058599136113090329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP0 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 0 q11EdgeS000G013082F02AtanP0 q11EdgeS000G013082F02AtanP1 q11EdgeS000G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9223a4ca4c97ce8e : q11EdgeS000G013082F02AtanP2 = N3.frac (49823821764336465093151500910513328241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP2_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP2 = N3.frac (49823821764336465093151500910513328241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9223a4ca4c97ce8e
  have hBridge2 : q11EdgeS000G013082F02AtanP1 = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_519668317e5d1c01
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7058599136113090329 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (49823821764336465093151500910513328241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP1 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (49823821764336465093151500910513328241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49823821764336465093151500910513328241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (49823821764336465093151500910513328241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP1 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 1 q11EdgeS000G013082F02AtanP1 q11EdgeS000G013082F02AtanP2 q11EdgeS000G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_837caf05d80bbd3f : q11EdgeS000G013082F02AtanP3 = N3.frac (351686385263597960515179515148134110923220751625659681289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP3_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP3 = N3.frac (351686385263597960515179515148134110923220751625659681289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_837caf05d80bbd3f
  have hBridge2 : q11EdgeS000G013082F02AtanP2 = N3.frac (49823821764336465093151500910513328241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9223a4ca4c97ce8e
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49823821764336465093151500910513328241 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (351686385263597960515179515148134110923220751625659681289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP2 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (351686385263597960515179515148134110923220751625659681289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351686385263597960515179515148134110923220751625659681289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (351686385263597960515179515148134110923220751625659681289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP2 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 2 q11EdgeS000G013082F02AtanP2 q11EdgeS000G013082F02AtanP3 q11EdgeS000G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c6b17f353e26cac : q11EdgeS000G013082F02AtanP4 = N3.frac (2482413215204368025358089285587909008236937130102581550317543904503008154081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP4_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP4 = N3.frac (2482413215204368025358089285587909008236937130102581550317543904503008154081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c6b17f353e26cac
  have hBridge2 : q11EdgeS000G013082F02AtanP3 = N3.frac (351686385263597960515179515148134110923220751625659681289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_837caf05d80bbd3f
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351686385263597960515179515148134110923220751625659681289 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2482413215204368025358089285587909008236937130102581550317543904503008154081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP3 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (2482413215204368025358089285587909008236937130102581550317543904503008154081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2482413215204368025358089285587909008236937130102581550317543904503008154081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2482413215204368025358089285587909008236937130102581550317543904503008154081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP3 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 3 q11EdgeS000G013082F02AtanP3 q11EdgeS000G013082F02AtanP4 q11EdgeS000G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e28cb86b80417cee : q11EdgeS000G013082F02AtanP5 = N3.frac (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP5_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP5 = N3.frac (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e28cb86b80417cee
  have hBridge2 : q11EdgeS000G013082F02AtanP4 = N3.frac (2482413215204368025358089285587909008236937130102581550317543904503008154081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c6b17f353e26cac
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2482413215204368025358089285587909008236937130102581550317543904503008154081 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP4 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP4 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 4 q11EdgeS000G013082F02AtanP4 q11EdgeS000G013082F02AtanP5 q11EdgeS000G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80f733141afc45b0 : q11EdgeS000G013082F02AtanP6 = N3.frac (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanP6_exact : (q11EdgeS000G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G013082F02AtanP6 = N3.frac (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80f733141afc45b0
  have hBridge2 : q11EdgeS000G013082F02AtanP5 = N3.frac (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e28cb86b80417cee
  have hBridge3 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2656802427 : Int) * (2656802427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (7058599136113090329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F02AtanDown ^ 2) = (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanDown) := pow_two q11EdgeS000G013082F02AtanDown
  have hBridge10 : (q11EdgeS000G013082F02AtanDown ^ 2) = N3.frac (7058599136113090329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17522359776317271134440044904086498437706372897991980652436572681241740960429291247650702982649 : Int) * (7058599136113090329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F02AtanP5 * (q11EdgeS000G013082F02AtanDown ^ 2)) = N3.frac (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F02AtanP5 * (q11EdgeS000G013082F02AtanDown ^ 2)) = q11EdgeS000G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F02AtanDown ^ 2) 5 q11EdgeS000G013082F02AtanP5 q11EdgeS000G013082F02AtanP6 q11EdgeS000G013082F02AtanP5_exact hBridge19
def q11EdgeS000G013082F02AtanSeries : QI := ⟨((10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Rat) / (5005 * 2 ^ 507)), ((10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G013082F02AtanShifted : QI := ⟨((10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Rat) / (5005 * 2 ^ 507)), ((10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G013082F02AtanPositive : QI := ⟨((62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G013082F02AtanValue : QI := ⟨((1721795262689 : Rat) / 1099511627776), ((1721795262691 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81561bdbaeb95e7c : q11EdgeS000G013082F02AtanSeries.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7eb860d5f0c881f1 : q11EdgeS000G013082F02AtanSeries.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanSeries_exact : atser q11EdgeS000G013082F02AtanRatio = q11EdgeS000G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082F02AtanRatio q11EdgeS000G013082F02AtanDown q11EdgeS000G013082F02AtanUp q11EdgeS000G013082F02AtanH0 q11EdgeS000G013082F02AtanP6 q11EdgeS000G013082F02AtanSeries
    q11EdgeS000G013082F02AtanDown_exact q11EdgeS000G013082F02AtanUp_exact q11EdgeS000G013082F02AtanH0_exact q11EdgeS000G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02AtanDown = N3.frac (2656802427) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082F02AtanUp = N3.frac (5313604855) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082F02AtanH0 = N3.frac (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e2c88ac95d4c9113
  have hBridge7 : q11EdgeS000G013082F02AtanP6 = N3.frac (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80f733141afc45b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2656802427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2656802427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2656802427 : Int) * (970857874615337639961707004016807964816101101485320714845124918830960780740476376070941748929220253118405365272806409973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (2579377557550090733274715355334754149716348015103573380073902813468274605013112493081442762730777019702533692826613587117423404471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) = N3.frac (2579377557550090733274715355334754149716348015103573380073902813468274605013112493081442762730777019702533692826613587117423404471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2656802427 : Int) * (123683313579775852723396327404762188650637469112238210484648104753959842806576046003507338631552492868653056701521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) = N3.frac (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat)) = N3.frac (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2579377557550090733274715355334754149716348015103573380073902813468274605013112493081442762730777019702533692826613587117423404471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) - ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat))) = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2579377557550090733274715355334754149716348015103573380073902813468274605013112493081442762730777019702533692826613587117423404471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (328602127698150543631513922331858794164845483034532013017749930951270748229049730582181947788619521831337633265569607391467 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10134397415534677261278542727750431612580058984036342918739856636083938296408412824820595661082772640155817621783929287739214984600877193173659036692281707 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) + ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat))) = N3.frac (10134397415534677261278542727750431612580058984036342918739856636083938296408412824820595661082772640155817621783929287739214984600877193173659036692281707) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5313604855 : Int) * 549755813888 - (2656802427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G013082F02AtanUp - q11EdgeS000G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((10134397415534677261278542727750431612580058984036342918739856636083938296408412824820595661082772640155817621783929287739214984600877193173659036692281707 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) + ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F02AtanUp - q11EdgeS000G013082F02AtanDown)) = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082F02AtanSeries.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81561bdbaeb95e7c
  have hBridge52 : q11EdgeS000G013082F02AtanSeries.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7eb860d5f0c881f1
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) - ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat))) = q11EdgeS000G013082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanH0) + ((q11EdgeS000G013082F02AtanDown * q11EdgeS000G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F02AtanUp - q11EdgeS000G013082F02AtanDown)) = q11EdgeS000G013082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_17646a1d94ed4127 : q11EdgeS000G013082F02AtanShifted.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_650b569985f91d8b : q11EdgeS000G013082F02AtanShifted.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanShifted_exact : atanS q11EdgeS000G013082F02AtanReduced = q11EdgeS000G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082F02AtanReduced q11EdgeS000G013082F02AtanRatio q11EdgeS000G013082F02AtanIndex q11EdgeS000G013082F02AtanSeries q11EdgeS000G013082F02AtanShifted
    q11EdgeS000G013082F02AtanIndex_exact q11EdgeS000G013082F02AtanRatio_exact q11EdgeS000G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02AtanSeries.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81561bdbaeb95e7c
  have hBridge5 : q11EdgeS000G013082F02AtanSeries.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7eb860d5f0c881f1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082F02AtanSeries.lo) = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082F02AtanSeries.hi) = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082F02AtanShifted.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17646a1d94ed4127
  have hBridge17 : q11EdgeS000G013082F02AtanShifted.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_650b569985f91d8b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082F02AtanSeries.lo) = q11EdgeS000G013082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082F02AtanSeries.hi) = q11EdgeS000G013082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b031d5d1cf82db68 : q11EdgeS000G013082F02AtanPositive.lo = N3.frac (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20a6181cdcb31bb3 : q11EdgeS000G013082F02AtanPositive.hi = N3.frac (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F02AtanPositive_exact : atanP q11EdgeS000G013082F02AtanMagnitude = q11EdgeS000G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082F02AtanMagnitude q11EdgeS000G013082F02AtanReduced q11EdgeS000G013082F02AtanShifted q11EdgeS000G013082F02AtanPositive
    q11EdgeS000G013082F02AtanReduced_exact q11EdgeS000G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02AtanMagnitude = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (61333149338262134581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61036744905762134580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082F02AtanShifted.lo = N3.frac (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17646a1d94ed4127
  have hBridge24 : q11EdgeS000G013082F02AtanShifted.hi = N3.frac (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_650b569985f91d8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (10134397417441946730801435930639212634932939521178888536908579855084192273816247975308013499059107118406889071448838197683384924492444224213067956120746347 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F02AtanShifted.hi) = N3.frac (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (10134397415534677261278542727497407974252483065440077198544325364577007274471823174796928214250294164019449329235649187941977952790747215559170439000852117 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F02AtanShifted.lo) = N3.frac (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082F02AtanPositive.lo = N3.frac (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b031d5d1cf82db68
  have hBridge46 : q11EdgeS000G013082F02AtanPositive.hi = N3.frac (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20a6181cdcb31bb3
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F02AtanShifted.hi) = q11EdgeS000G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F02AtanShifted.lo) = q11EdgeS000G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082F02AtanValue_exact : atanI q11EdgeS000G013082F02AtanArgument = q11EdgeS000G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082F02AtanArgument q11EdgeS000G013082F02AtanMagnitude q11EdgeS000G013082F02AtanPositive q11EdgeS000G013082F02AtanValue
    q11EdgeS000G013082F02AtanMagnitude_exact q11EdgeS000G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02AtanArgument = N3.frac (61333149338262134581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (61333149338262134581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61333149338262134581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F02AtanPositive.lo = N3.frac (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b031d5d1cf82db68
  have hBridge10 : q11EdgeS000G013082F02AtanPositive.hi = N3.frac (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20a6181cdcb31bb3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721795262689 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22235202939473011075154726025492511204833751462955718447934859954120641621584186508468534422269240933826506403834236347914963836251427011145955897882291749133473697234944 rfl
  have hInt13 : (62635946985186383034998971982091177010335450800031568733351355996545563224987606225673343852497363293620818107677486031989930325546317808581829529926597619333607773795969 : Int) * 1099511627776 < ((1721795262689 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17763136886015734187091402960401370037461886819382023913793346338167321393565706429008923615062668994250124099238122429919831986532157930826478869170508250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G013082F02AtanPositive.lo) = N3.frac (1721795262689) 1099511627776 := root129_rdn_cert (1721795262689 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721795262691 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22235203159366209729764706707452282529368897474925257953158252893007723723479848093658512095722441718036325787366744151753655709038318447010648907763463023354471207927807 rfl
  have hInt17 : (62635946985222761313349958806095440436137809535928956751821063529283148867478323230655274033265419523948224619021471116636672711378133479131424833143296729765821021849983 : Int) * 1099511627776 ≤ (1721795262691 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17763136666122535532481422278441598712926740807412484408569953399280239291670044843818945941609468210040304715705614626081140113745266494961785859289336976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G013082F02AtanPositive.hi) = N3.frac (1721795262691) 1099511627776 := root129_rup_cert (1721795262691 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082F02AtanValue.lo = N3.frac (1721795262689) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082F02AtanValue.hi = N3.frac (1721795262691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721795262689 : Int) * 1099511627776 = (1721795262689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082F02AtanPositive.lo) = q11EdgeS000G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721795262691 : Int) * 1099511627776 = (1721795262691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082F02AtanPositive.hi) = q11EdgeS000G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082F02 : EV := ⟨⟨((3226162651311 : Rat) / 1099511627776), ((3226162651417 : Rat) / 1099511627776)⟩, ⟨((3497538323297 : Rat) / 2199023255552), ((874384580835 : Rat) / 549755813888)⟩, ⟨((1721795262689 : Rat) / 1099511627776), ((1721795262691 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082F02AtU_exact : edge q11EdgeS000G013082F02U q11EdgeS000G013082Y = q11EdgeS000G013082F02 := by
  refine q11Edge082_exact q11EdgeS000G013082F02U q11EdgeS000G013082Y q11EdgeS000G013082F02LogArgument q11EdgeS000G013082F02AtanArgument q11EdgeS000G013082F02LogValue q11EdgeS000G013082F02AtanValue q11EdgeS000G013082F02
    q11EdgeS000G013082F02LogArgument_exact q11EdgeS000G013082F02AtanArgument_exact q11EdgeS000G013082F02LogValue_exact q11EdgeS000G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F02U = N3.frac (61333149338262134581) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (61333149338262134581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61333149338262134581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082F02LogValue.lo = N3.frac (3497538323297) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082F02LogValue.hi = N3.frac (874384580835) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497538323297 : Int) * (2199023255552 : Int) = (3497538323297 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) = N3.frac (3497538323297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874384580835 : Int) * (549755813888 : Int) = (874384580835 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) = N3.frac (874384580835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082F02AtanValue.lo = N3.frac (1721795262689) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082F02AtanValue.hi = N3.frac (1721795262691) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497538323297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298515067745 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298515067745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61333149338262134581 : Int) * (1298515067745 : Int) * (5498147590584658580668940288000 : Int) = (15928403713597531521203104437969 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (15928403713597531521203104437969) (5498147590584658580668940288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1721795262689 : Int) * (85908556102885290322952192 : Int) = (3189673423240759181203125 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.lo) = N3.frac (3189673423240759181203125) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15928403713597531521203104437969 : Int) * 85908556102885290322952192 + (3189673423240759181203125 : Int) * 5498147590584658580668940288000) * (5498147590584658580668940288000 : Int) = (16132542812684940108800104437969 : Int) * 5498147590584658580668940288000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.lo)) = N3.frac (16132542812684940108800104437969) (5498147590584658580668940288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874384580835 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324628766947 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (324628766947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (61333149338262134581 : Int) * (324628766947 : Int) * (6872684488230823225836175360000 : Int) = (19910504642656245756890198494207 : Int) * 12501340258005845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (19910504642656245756890198494207) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1721795262691 : Int) * (85908556102885290322952192 : Int) = (3189673423244464236609375 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.hi) = N3.frac (3189673423244464236609375) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((19910504642656245756890198494207 : Int) * 85908556102885290322952192 + (3189673423244464236609375 : Int) * 6872684488230823225836175360000) * (6872684488230823225836175360000 : Int) = (20165678516515802895818948494207 : Int) * 6872684488230823225836175360000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.hi)) = N3.frac (20165678516515802895818948494207) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498147590584658580668940288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3226162651311 : Int) * 5498147590584658580668940288000 ≤ (16132542812684940108800104437969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1439292855238801307272891858944 rfl
  have hInt80 : (16132542812684940108800104437969 : Int) * 1099511627776 < ((3226162651311 : Int)+1) * 5498147590584658580668940288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4058854735345857273396048429055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.lo))) = N3.frac (3226162651311) 1099511627776 := root129_rdn_cert (3226162651311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6872684488230823225836175360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3226162651417 : Int)-1) * 6872684488230823225836175360000 < (20165678516515802895818948494207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5435636729436950383914366533631 rfl
  have hInt84 : (20165678516515802895818948494207 : Int) * 1099511627776 ≤ (3226162651417 : Int) * 6872684488230823225836175360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437047758793872841921808826368 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.hi))) = N3.frac (3226162651417) 1099511627776 := root129_rup_cert (3226162651417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082F02.g.lo = N3.frac (3226162651311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3226162651311 : Int) * 1099511627776 = (3226162651311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.lo))) = q11EdgeS000G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082F02.g.hi = N3.frac (3226162651417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3226162651417 : Int) * 1099511627776 = (3226162651417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F02AtanValue.hi))) = q11EdgeS000G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082F02.l.lo = N3.frac (3497538323297) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497538323297 : Int) * 2199023255552 = (3497538323297 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.lo) = q11EdgeS000G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082F02.l.hi = N3.frac (874384580835) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874384580835 : Int) * 549755813888 = (874384580835 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F02LogValue.hi) = q11EdgeS000G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082F02.a.lo = N3.frac (1721795262689) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721795262689 : Int) * 1099511627776 = (1721795262689 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082F02AtanValue.lo = q11EdgeS000G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082F02.a.hi = N3.frac (1721795262691) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721795262691 : Int) * 1099511627776 = (1721795262691 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082F02AtanValue.hi = q11EdgeS000G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082F02_exact : edge (q11EdgeS000G013082X + frequencyEdge 2) q11EdgeS000G013082Y = q11EdgeS000G013082F02 := by
  rw [q11EdgeS000G013082F02U_exact]
  exact q11EdgeS000G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
