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
def q11EdgeS000G013082F01U : Rat := ((48831809080256289581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082F01LogArgument : Rat := ((2384633433638206261233486075309329155561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082F01AtanArgument : Rat := ((48831809080256289581 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082F01U_exact : q11EdgeS000G013082X + frequencyEdge 1 = q11EdgeS000G013082F01U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 2 + (3 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (48831809080256289581 : Int) * 12501340258005845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G013082X + frequencyEdge 1) = N3.frac (48831809080256289581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082F01U = N3.frac (48831809080256289581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48831809080256289581 : Int) * 12501340258005845000 = (48831809080256289581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X + frequencyEdge 1) = q11EdgeS000G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082F01LogArgument_exact : q11EdgeS000G013082F01U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082F01LogArgument := by
  have hBridge1 : q11EdgeS000G013082F01U = N3.frac (48831809080256289581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48831809080256289581 : Int) * (48831809080256289581 : Int) * (156283508246437647231616054164025000000 : Int) = (2384545578050600614177236075309329155561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082F01U * q11EdgeS000G013082F01U) = N3.frac (2384545578050600614177236075309329155561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01U ^ 2) = (q11EdgeS000G013082F01U * q11EdgeS000G013082F01U) := pow_two q11EdgeS000G013082F01U
  have hBridge8 : (q11EdgeS000G013082F01U ^ 2) = N3.frac (2384545578050600614177236075309329155561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2384545578050600614177236075309329155561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082F01U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082F01LogArgument = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 = (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082F01U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082F01AtanArgument_exact : q11EdgeS000G013082F01U / q11EdgeS000G013082Y = q11EdgeS000G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G013082F01U = N3.frac (48831809080256289581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48831809080256289581 : Int) * 2500268051601169 * (296404432500000000 : Int) = (48831809080256289581 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082F01U / q11EdgeS000G013082Y) = N3.frac (48831809080256289581) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082F01AtanArgument = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48831809080256289581 : Int) * 296404432500000000 = (48831809080256289581 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082F01U / q11EdgeS000G013082Y) = q11EdgeS000G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082F01LogK : Int := 4
def q11EdgeS000G013082F01LogDown : Rat := ((524274005637 : Rat) / 549755813888)
def q11EdgeS000G013082F01LogUp : Rat := ((1048548011275 : Rat) / 1099511627776)
def q11EdgeS000G013082F01LogY : Rat := ((-25481808251 : Rat) / 1074029819525)
theorem q11EdgeS000G013082F01LogK_exact : logRed q11EdgeS000G013082F01LogArgument = q11EdgeS000G013082F01LogK := by
  have hBridge1 : q11EdgeS000G013082F01LogArgument = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (54471233468425686148002547004483502041 : Int) * 2384633433638206261233486075309329155561 + (-831142875904061665099276918811650731622 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082F01LogArgument.num = (2384633433638206261233486075309329155561 : Int) ∧ q11EdgeS000G013082F01LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (54471233468425686148002547004483502041) (-831142875904061665099276918811650731622) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2384633433638206261233486075309329155561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2384633433638206261233486075309329155561 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2384633433638206261233486075309329155561 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500536131943002355705856866624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2384633433638206261233486075309329155561 : Int) * 1 * (2500536131943002355705856866624400000000 : Int) = (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082F01LogArgument / pow2z (4 : Int)) = N3.frac (2384633433638206261233486075309329155561) (2500536131943002355705856866624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2500536131943002355705856866624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500536131943002355705856866624399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2384633433638206261233486075309329155561 : Int) * 3 ≤ (4 : Int) * 2500536131943002355705856866624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2848244226857390639122969240569612533317 rfl
  have hBridge42 : (q11EdgeS000G013082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2500536131943002355705856866624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500536131943002355705856866624399999999 rfl
  have hInt45 : (2 : Int) * 2500536131943002355705856866624400000000 ≤ (2384633433638206261233486075309329155561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2152828037028614072288744492679187466683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 126 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2384633433638206261233486075309329155561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G013082F01LogDown_exact : rdn (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK) = q11EdgeS000G013082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogArgument = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2500536131943002355705856866624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384633433638206261233486075309329155561 : Int) * 1 * (2500536131943002355705856866624400000000 : Int) = (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK) = N3.frac (2384633433638206261233486075309329155561) (2500536131943002355705856866624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2500536131943002355705856866624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048548011274 : Int) * 2500536131943002355705856866624400000000 ≤ (2384633433638206261233486075309329155561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000654557591996249278537025965032462336 rfl
  have hInt18 : (2384633433638206261233486075309329155561 : Int) * 1099511627776 < ((1048548011274 : Int)+1) * 2500536131943002355705856866624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499881574351006106427319840659367537663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK)) = N3.frac (1048548011274) 1099511627776 := root129_rdn_cert (1048548011274 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F01LogDown = N3.frac (524274005637) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048548011274 : Int) * 549755813888 = (524274005637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK)) = q11EdgeS000G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F01LogUp_exact : rup (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK) = q11EdgeS000G013082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogArgument = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2500536131943002355705856866624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384633433638206261233486075309329155561 : Int) * 1 * (2500536131943002355705856866624400000000 : Int) = (2384633433638206261233486075309329155561 : Int) * 156283508246437647231616054164025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK) = N3.frac (2384633433638206261233486075309329155561) (2500536131943002355705856866624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2500536131943002355705856866624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048548011275 : Int)-1) * 2500536131943002355705856866624400000000 < (2384633433638206261233486075309329155561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000654557591996249278537025965032462335 rfl
  have hInt18 : (2384633433638206261233486075309329155561 : Int) * 1099511627776 ≤ (1048548011275 : Int) * 2500536131943002355705856866624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1499881574351006106427319840659367537664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK)) = N3.frac (1048548011275) 1099511627776 := root129_rup_cert (1048548011275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F01LogUp = N3.frac (1048548011275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048548011275 : Int) * 1099511627776 = (1048548011275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082F01LogArgument / pow2z q11EdgeS000G013082F01LogK)) = q11EdgeS000G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F01LogY_exact : logCoordinate q11EdgeS000G013082F01LogDown = q11EdgeS000G013082F01LogY := by
  have hBridge1 : q11EdgeS000G013082F01LogDown = N3.frac (524274005637) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524274005637 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25481808251 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082F01LogDown - (1 : Rat)) = N3.frac (-25481808251) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524274005637 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074029819525 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082F01LogDown + (1 : Rat)) = N3.frac (1074029819525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25481808251 : Int) * 549755813888 * (1074029819525 : Int) = (-25481808251 : Int) * 549755813888 * (1074029819525 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082F01LogDown - (1 : Rat)) / (q11EdgeS000G013082F01LogDown + (1 : Rat))) = N3.frac (-25481808251) (1074029819525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082F01LogDown = ((q11EdgeS000G013082F01LogDown - (1 : Rat)) / (q11EdgeS000G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082F01LogDown = N3.frac (-25481808251) (1074029819525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt23 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25481808251 : Int) * 1074029819525 = (-25481808251 : Int) * 1074029819525 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082F01LogDown = q11EdgeS000G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082F01LogH0 : Rat := ((1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188 : Rat) / 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125)
def q11EdgeS000G013082F01LogH1 : Rat := ((409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063 : Rat) / 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125)
def q11EdgeS000G013082F01LogH2 : Rat := ((212831508754641304969775487603729574382559755393415498530704066372944766688 : Rat) / 1063729664522716686586355277839351280055762573474878736156871732893798828125)
def q11EdgeS000G013082F01LogH3 : Rat := ((131792511854935966821774714869069682342984993224063 : Rat) / 922143675501516586705894379276761790141132051953125)
def q11EdgeS000G013082F01LogH4 : Rat := ((12694784488483611368592884 : Rat) / 114200465269661503051336875)
def q11EdgeS000G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F01LogP1 : Rat := ((649322551740731679001 : Rat) / 1153540053228904071225625)
def q11EdgeS000G013082F01LogP2 : Rat := ((421619776199095168379568323377640504358001 : Rat) / 1330654654403342837959443548739916003089656640625)
def q11EdgeS000G013082F01LogP3 : Rat := ((273767228945952683347977462145146917289777996755437538318037001 : Rat) / 1534963440869721048465159131081314978435443828968078984353350263916015625)
def q11EdgeS000G013082F01LogP4 : Rat := ((177763235682175096629390645030441368076666250284786957493029612936411372273172716001 : Rat) / 1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625)
def q11EdgeS000G013082F01LogP5 : Rat := ((115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001 : Rat) / 2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625)
def q11EdgeS000G013082F01LogP6 : Rat := ((74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001 : Rat) / 2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625)
theorem q11EdgeS000G013082F01LogH6_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 6 0 = q11EdgeS000G013082F01LogH6 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082F01LogH5_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 5 1 = q11EdgeS000G013082F01LogH5 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153540053228904071225625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH6)) = q11EdgeS000G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 5 0 q11EdgeS000G013082F01LogH6 q11EdgeS000G013082F01LogH5 q11EdgeS000G013082F01LogH6_exact hBridge32
theorem q11EdgeS000G013082F01LogH4_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 4 2 = q11EdgeS000G013082F01LogH4 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH4 = N3.frac (12694784488483611368592884) (114200465269661503051336875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12688940585517944783481875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (1 : Int) * (12688940585517944783481875 : Int) = (649322551740731679001 : Int) * 1153540053228904071225625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH5) = N3.frac (649322551740731679001) (12688940585517944783481875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12688940585517944783481875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114200465269661503051336875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12688940585517944783481875 + (649322551740731679001 : Int) * 9) * (114200465269661503051336875 : Int) = (12694784488483611368592884 : Int) * 9 * 12688940585517944783481875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH5)) = N3.frac (12694784488483611368592884) (114200465269661503051336875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114200465269661503051336875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114200465269661503051336875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12694784488483611368592884 : Int) * 114200465269661503051336875 = (12694784488483611368592884 : Int) * 114200465269661503051336875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH5)) = q11EdgeS000G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 4 1 q11EdgeS000G013082F01LogH5 q11EdgeS000G013082F01LogH4 q11EdgeS000G013082F01LogH5_exact hBridge32
theorem q11EdgeS000G013082F01LogH3_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 3 3 = q11EdgeS000G013082F01LogH3 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH3 = N3.frac (131792511854935966821774714869069682342984993224063) (922143675501516586705894379276761790141132051953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH4 = N3.frac (12694784488483611368592884) (114200465269661503051336875) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114200465269661503051336875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131734810785930940957984911325251684305876007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (12694784488483611368592884 : Int) * (131734810785930940957984911325251684305876007421875 : Int) = (8243009857860837684257649116856862444140828884 : Int) * 1153540053228904071225625 * 114200465269661503051336875 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH4) = N3.frac (8243009857860837684257649116856862444140828884) (131734810785930940957984911325251684305876007421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131734810785930940957984911325251684305876007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (922143675501516586705894379276761790141132051953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131734810785930940957984911325251684305876007421875 + (8243009857860837684257649116856862444140828884 : Int) * 7) * (922143675501516586705894379276761790141132051953125 : Int) = (131792511854935966821774714869069682342984993224063 : Int) * 7 * 131734810785930940957984911325251684305876007421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH4)) = N3.frac (131792511854935966821774714869069682342984993224063) (922143675501516586705894379276761790141132051953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922143675501516586705894379276761790141132051953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (922143675501516586705894379276761790141132051953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131792511854935966821774714869069682342984993224063 : Int) * 922143675501516586705894379276761790141132051953125 = (131792511854935966821774714869069682342984993224063 : Int) * 922143675501516586705894379276761790141132051953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH4)) = q11EdgeS000G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 3 2 q11EdgeS000G013082F01LogH4 q11EdgeS000G013082F01LogH3 q11EdgeS000G013082F01LogH4_exact hBridge32
theorem q11EdgeS000G013082F01LogH2_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 2 4 = q11EdgeS000G013082F01LogH2 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH2 = N3.frac (212831508754641304969775487603729574382559755393415498530704066372944766688) (1063729664522716686586355277839351280055762573474878736156871732893798828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH3 = N3.frac (131792511854935966821774714869069682342984993224063) (922143675501516586705894379276761790141132051953125) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (922143675501516586705894379276761790141132051953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (131792511854935966821774714869069682342984993224063 : Int) * (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) = (85575850097967652504432035859318371407240698439751299329719794185001063 : Int) * 1153540053228904071225625 * 922143675501516586705894379276761790141132051953125 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH3) = N3.frac (85575850097967652504432035859318371407240698439751299329719794185001063) (1063729664522716686586355277839351280055762573474878736156871732893798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1063729664522716686586355277839351280055762573474878736156871732893798828125 + (85575850097967652504432035859318371407240698439751299329719794185001063 : Int) * 5) * (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) = (212831508754641304969775487603729574382559755393415498530704066372944766688 : Int) * 5 * 1063729664522716686586355277839351280055762573474878736156871732893798828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH3)) = N3.frac (212831508754641304969775487603729574382559755393415498530704066372944766688) (1063729664522716686586355277839351280055762573474878736156871732893798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212831508754641304969775487603729574382559755393415498530704066372944766688 : Int) * 1063729664522716686586355277839351280055762573474878736156871732893798828125 = (212831508754641304969775487603729574382559755393415498530704066372944766688 : Int) * 1063729664522716686586355277839351280055762573474878736156871732893798828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH3)) = q11EdgeS000G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 2 3 q11EdgeS000G013082F01LogH3 q11EdgeS000G013082F01LogH2 q11EdgeS000G013082F01LogH3_exact hBridge32
theorem q11EdgeS000G013082F01LogH1_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 1 5 = q11EdgeS000G013082F01LogH1 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH1 = N3.frac (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063) (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH2 = N3.frac (212831508754641304969775487603729574382559755393415498530704066372944766688) (1063729664522716686586355277839351280055762573474878736156871732893798828125) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1063729664522716686586355277839351280055762573474878736156871732893798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (212831508754641304969775487603729574382559755393415498530704066372944766688 : Int) * (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) = (138196298355393566057085081889890046842952020063941165613670043730017684923041502357438453918688 : Int) * 1153540053228904071225625 * 1063729664522716686586355277839351280055762573474878736156871732893798828125 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH2) = N3.frac (138196298355393566057085081889890046842952020063941165613670043730017684923041502357438453918688) (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 + (138196298355393566057085081889890046842952020063941165613670043730017684923041502357438453918688 : Int) * 3) * (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) = (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063 : Int) * 3 * 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH2)) = N3.frac (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063) (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063 : Int) * 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 = (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063 : Int) * 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH2)) = q11EdgeS000G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 1 4 q11EdgeS000G013082F01LogH2 q11EdgeS000G013082F01LogH1 q11EdgeS000G013082F01LogH2_exact hBridge32
theorem q11EdgeS000G013082F01LogH0_exact : hsum (q11EdgeS000G013082F01LogY ^ 2) 0 6 = q11EdgeS000G013082F01LogH0 := by
  have hBridge1 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt2 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge6 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge8 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F01LogH0 = N3.frac (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188) (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F01LogH1 = N3.frac (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063) (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125) := rfl
  have hInt19 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649322551740731679001 : Int) * (409156454243255019313232679539496813260827019862716209204076544928538981917009620759692490944153063 : Int) * (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) = (265674512930420271009724632870463100695164482888367918914177615916378633419935248880491800221799149363138199079926930063 : Int) * 1153540053228904071225625 * 1227054773834698877241526783372820769641952203527956804115388624654426892696259737772005157470703125 := rfl
  have hBridge23 : ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH1) = N3.frac (265674512930420271009724632870463100695164482888367918914177615916378633419935248880491800221799149363138199079926930063) (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 + (265674512930420271009724632870463100695164482888367918914177615916378633419935248880491800221799149363138199079926930063 : Int) * 1) * (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) = (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188 : Int) * 1 * 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH1)) = N3.frac (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188) (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188 : Int) * 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 = (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188 : Int) * 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F01LogY ^ 2) * q11EdgeS000G013082F01LogH1)) = q11EdgeS000G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 0 5 q11EdgeS000G013082F01LogH1 q11EdgeS000G013082F01LogH0 q11EdgeS000G013082F01LogH1_exact hBridge32
theorem q11EdgeS000G013082F01LogP0_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F01LogP0 := by
  have hBridge1 : q11EdgeS000G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082F01LogP1_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F01LogP1 := by
  have hBridge1 : q11EdgeS000G013082F01LogP1 = N3.frac (649322551740731679001) (1153540053228904071225625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (649322551740731679001 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP0 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (649322551740731679001 : Int) * 1153540053228904071225625 = (649322551740731679001 : Int) * 1153540053228904071225625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP0 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 0 q11EdgeS000G013082F01LogP0 q11EdgeS000G013082F01LogP1 q11EdgeS000G013082F01LogP0_exact hBridge19
theorem q11EdgeS000G013082F01LogP2_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F01LogP2 := by
  have hBridge1 : q11EdgeS000G013082F01LogP2 = N3.frac (421619776199095168379568323377640504358001) (1330654654403342837959443548739916003089656640625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP1 = N3.frac (649322551740731679001) (1153540053228904071225625) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330654654403342837959443548739916003089656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649322551740731679001 : Int) * (649322551740731679001 : Int) * (1330654654403342837959443548739916003089656640625 : Int) = (421619776199095168379568323377640504358001 : Int) * 1153540053228904071225625 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP1 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (421619776199095168379568323377640504358001) (1330654654403342837959443548739916003089656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330654654403342837959443548739916003089656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330654654403342837959443548739916003089656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421619776199095168379568323377640504358001 : Int) * 1330654654403342837959443548739916003089656640625 = (421619776199095168379568323377640504358001 : Int) * 1330654654403342837959443548739916003089656640625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP1 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 1 q11EdgeS000G013082F01LogP1 q11EdgeS000G013082F01LogP2 q11EdgeS000G013082F01LogP1_exact hBridge19
theorem q11EdgeS000G013082F01LogP3_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F01LogP3 := by
  have hBridge1 : q11EdgeS000G013082F01LogP3 = N3.frac (273767228945952683347977462145146917289777996755437538318037001) (1534963440869721048465159131081314978435443828968078984353350263916015625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP2 = N3.frac (421619776199095168379568323377640504358001) (1330654654403342837959443548739916003089656640625) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (1330654654403342837959443548739916003089656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534963440869721048465159131081314978435443828968078984353350263916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421619776199095168379568323377640504358001 : Int) * (649322551740731679001 : Int) * (1534963440869721048465159131081314978435443828968078984353350263916015625 : Int) = (273767228945952683347977462145146917289777996755437538318037001 : Int) * 1330654654403342837959443548739916003089656640625 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP2 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (273767228945952683347977462145146917289777996755437538318037001) (1534963440869721048465159131081314978435443828968078984353350263916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534963440869721048465159131081314978435443828968078984353350263916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534963440869721048465159131081314978435443828968078984353350263916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273767228945952683347977462145146917289777996755437538318037001 : Int) * 1534963440869721048465159131081314978435443828968078984353350263916015625 = (273767228945952683347977462145146917289777996755437538318037001 : Int) * 1534963440869721048465159131081314978435443828968078984353350263916015625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP2 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 2 q11EdgeS000G013082F01LogP2 q11EdgeS000G013082F01LogP3 q11EdgeS000G013082F01LogP2_exact hBridge19
theorem q11EdgeS000G013082F01LogP4_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F01LogP4 := by
  have hBridge1 : q11EdgeS000G013082F01LogP4 = N3.frac (177763235682175096629390645030441368076666250284786957493029612936411372273172716001) (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP3 = N3.frac (273767228945952683347977462145146917289777996755437538318037001) (1534963440869721048465159131081314978435443828968078984353350263916015625) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (1534963440869721048465159131081314978435443828968078984353350263916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273767228945952683347977462145146917289777996755437538318037001 : Int) * (649322551740731679001 : Int) * (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 : Int) = (177763235682175096629390645030441368076666250284786957493029612936411372273172716001 : Int) * 1534963440869721048465159131081314978435443828968078984353350263916015625 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP3 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (177763235682175096629390645030441368076666250284786957493029612936411372273172716001) (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177763235682175096629390645030441368076666250284786957493029612936411372273172716001 : Int) * 1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 = (177763235682175096629390645030441368076666250284786957493029612936411372273172716001 : Int) * 1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP3 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 3 q11EdgeS000G013082F01LogP3 q11EdgeS000G013082F01LogP4 q11EdgeS000G013082F01LogP3_exact hBridge19
theorem q11EdgeS000G013082F01LogP5_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F01LogP5 := by
  have hBridge1 : q11EdgeS000G013082F01LogP5 = N3.frac (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001) (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP4 = N3.frac (177763235682175096629390645030441368076666250284786957493029612936411372273172716001) (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177763235682175096629390645030441368076666250284786957493029612936411372273172716001 : Int) * (649322551740731679001 : Int) * (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 : Int) = (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001 : Int) * 1770641809285279765139288287695268065861402891093732762071267856644194650355353156958160400390625 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP4 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001) (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001 : Int) * 2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 = (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001 : Int) * 2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP4 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 4 q11EdgeS000G013082F01LogP4 q11EdgeS000G013082F01LogP5 q11EdgeS000G013082F01LogP4_exact hBridge19
theorem q11EdgeS000G013082F01LogP6_exact : (q11EdgeS000G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F01LogP6 := by
  have hBridge1 : q11EdgeS000G013082F01LogP6 = N3.frac (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001) (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625) := rfl
  have hBridge2 : q11EdgeS000G013082F01LogP5 = N3.frac (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001) (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625) := rfl
  have hBridge3 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hInt4 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge8 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge10 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge9.trans hBridge8
  have hInt11 : (2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115425677798839019003575468140659610112392124542038777395063690421811475974428322448905522503684068395001 : Int) * (649322551740731679001 : Int) * (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 : Int) = (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001 : Int) * 2042506246932264631226309360604576990648588169269833819230030812257751758072860913649342019305954231562213993072509765625 * 1153540053228904071225625 := rfl
  have hBridge15 : (q11EdgeS000G013082F01LogP5 * (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001) (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001 : Int) * 2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 = (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001 : Int) * 2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 := rfl
  have hBridge19 : (q11EdgeS000G013082F01LogP5 * (q11EdgeS000G013082F01LogY ^ 2)) = q11EdgeS000G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01LogY ^ 2) 5 q11EdgeS000G013082F01LogP5 q11EdgeS000G013082F01LogP6 q11EdgeS000G013082F01LogP5_exact hBridge19
def q11EdgeS000G013082F01LogPositive : QI := ⟨((374538874609 : Rat) / 137438953472), ((1498155498437 : Rat) / 549755813888)⟩
theorem q11EdgeS000G013082F01LogPositive_exact : logPos q11EdgeS000G013082F01LogArgument q11EdgeS000G013082F01LogK = q11EdgeS000G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082F01LogArgument q11EdgeS000G013082F01LogK q11EdgeS000G013082F01LogDown q11EdgeS000G013082F01LogUp q11EdgeS000G013082F01LogY q11EdgeS000G013082F01LogH0 q11EdgeS000G013082F01LogP6 q11EdgeS000G013082F01LogPositive
    q11EdgeS000G013082F01LogDown_exact q11EdgeS000G013082F01LogUp_exact q11EdgeS000G013082F01LogY_exact q11EdgeS000G013082F01LogH0_exact q11EdgeS000G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01LogDown = N3.frac (524274005637) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082F01LogUp = N3.frac (1048548011275) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082F01LogY = N3.frac (-25481808251) (1074029819525) := rfl
  have hBridge7 : q11EdgeS000G013082F01LogH0 = N3.frac (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188) (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125) := rfl
  have hBridge8 : q11EdgeS000G013082F01LogP6 = N3.frac (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001) (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524274005637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524274005636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074029819525 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074029819524 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25481808251 : Int) * 1 < (0 : Int) * 1074029819525 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25481808250 rfl
  have hBridge16 : q11EdgeS000G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082F01LogY) = N3.frac (25481808251) (1074029819525) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25481808251) (1074029819525))
  have hInt18 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25481808251 : Int) * (1415722503636989809710842111531842317620166765786883204645325530510538346977912548407874511179248081621977435398329194508188 : Int) * (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) = (-36075169374303424441892656441790361818364528176424184951704577631944388292473672890776213632339955506250826076268964340232928865459188 : Int) * 1074029819525 * 1415456829124059389439832386898971854519471601303994836726411352894621968344492613158994019379026282472614297199249267578125 := rfl
  have hBridge22 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0) = N3.frac (-36075169374303424441892656441790361818364528176424184951704577631944388292473672890776213632339955506250826076268964340232928865459188) (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36075169374303424441892656441790361818364528176424184951704577631944388292473672890776213632339955506250826076268964340232928865459188 : Int) * (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) = (-72150338748606848883785312883580723636729056352848369903409155263888776584947345781552427264679911012501652152537928680465857730918376 : Int) * 1 * 1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) = N3.frac (-72150338748606848883785312883580723636729056352848369903409155263888776584947345781552427264679911012501652152537928680465857730918376) (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2530535367565796003766624454426329429736624327433566856998657952779811730099448915486287916406632669218241322358927418456550217715617706389725208282470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25481808251 : Int) * (74948495644745672773501577569142527398889227654124582407597772059659706116270705609602164858785653907275614157834610005074001 : Int) * (2530535367565796003766624454426329429736624327433566856998657952779811730099448915486287916406632669218241322358927418456550217715617706389725208282470703125 : Int) = (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 1074029819525 * 2356112764806613625541389462127307996203583645033495520999191926770178406513222936938630634531620565824476913616377944165767893850803375244140625 := rfl
  have hBridge32 : ((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) = N3.frac (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251) (2530535367565796003766624454426329429736624327433566856998657952779811730099448915486287916406632669218241322358927418456550217715617706389725208282470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1074029819525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25481808251 : Int) * (-25481808251 : Int) * (1153540053228904071225625 : Int) = (649322551740731679001 : Int) * 1074029819525 * 1074029819525 := rfl
  have hBridge37 : (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) = N3.frac (649322551740731679001) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082F01LogY ^ 2) = (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogY) := pow_two q11EdgeS000G013082F01LogY
  have hBridge39 : (q11EdgeS000G013082F01LogY ^ 2) = N3.frac (649322551740731679001) (1153540053228904071225625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153540053228904071225625 - (649322551740731679001 : Int) * 1) * (1153540053228904071225625 : Int) = (1152890730677163339546624 : Int) * 1 * 1153540053228904071225625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2)) = N3.frac (1152890730677163339546624) (1153540053228904071225625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2530535367565796003766624454426329429736624327433566856998657952779811730099448915486287916406632669218241322358927418456550217715617706389725208282470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153540053228904071225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2529110940492337518596174005153409482101097230497049272892672025356189471967972107854253042608190311423147966355638828491949836059279360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152890730677163339546624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 1153540053228904071225625 * (2529110940492337518596174005153409482101097230497049272892672025356189471967972107854253042608190311423147966355638828491949836059279360000000000000000000000 : Int) = (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 2530535367565796003766624454426329429736624327433566856998657952779811730099448915486287916406632669218241322358927418456550217715617706389725208282470703125 * (1152890730677163339546624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))) = N3.frac (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251) (2529110940492337518596174005153409482101097230497049272892672025356189471967972107854253042608190311423147966355638828491949836059279360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2529110940492337518596174005153409482101097230497049272892672025356189471967972107854253042608190311423147966355638828491949836059279360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * (1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 : Int) = (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 1 * 2529110940492337518596174005153409482101097230497049272892672025356189471967972107854253042608190311423147966355638828491949836059279360000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2)))) = N3.frac (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251) (1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G013082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048548011275 : Int) * 549755813888 - (524274005637 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048548011274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524274005637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048548011274 : Int) = (1 : Int) * 1099511627776 * (524274005637 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) / q11EdgeS000G013082F01LogDown) = N3.frac (1) (1048548011274) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72150338748606848883785312883580723636729056352848369903409155263888776584947345781552427264679911012501652152537928680465857730918376 : Int) * 1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 - (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625) * (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Int) = (-308079469475874817895187969029789265267516124109274682167839330085907966891866899211076843024240071666186032044327160538828816357511983709039767933561711713 : Int) * 1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 * 1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) = N3.frac (-308079469475874817895187969029789265267516124109274682167839330085907966891866899211076843024240071666186032044327160538828816357511983709039767933561711713) (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-308079469475874817895187969029789265267516124109274682167839330085907966891866899211076843024240071666186032044327160538828816357511983709039767933561711713 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000) * (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Int) = (17689860672506698988441062431031269386899926740277112539845602300034802281786807571511080620299853646529532345787801155497951208461202105621447058675986748319 : Int) * 6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogK : Rat) * L2.lo)) = N3.frac (17689860672506698988441062431031269386899926740277112539845602300034802281786807571511080620299853646529532345787801155497951208461202105621447058675986748319) (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72150338748606848883785312883580723636729056352848369903409155263888776584947345781552427264679911012501652152537928680465857730918376 : Int) * 1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 + (1909823194720317849276358553462892577668009089471889158175854353159053963565822031552352429326066525574846133778202381520661830547382251 : Int) * 1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625) * (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) = (-4621192042138122268133706763459910030224182644405834775556716551509948573018921917779658334974464482133728206548693163143905940760836588881414597099128809041 : Int) * 1520242842729542269875444869347352715317602639546892329150799427150321919004135664338849986764209950734293604375844403822422027587890625 * 1264555470246168759298087002576704741050548615248524636446336012678094735983986053927126521304095155711573983177819414245974918029639680000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) = N3.frac (-4621192042138122268133706763459910030224182644405834775556716551509948573018921917779658334974464482133728206548693163143905940760836588881414597099128809041) (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048548011274 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4621192042138122268133706763459910030224182644405834775556716551509948573018921917779658334974464482133728206548693163143905940760836588881414597099128809041 : Int) * 1048548011274 + (1 : Int) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000) * (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) = (-4621192042045259785765686064122457348164835120473875286277041119515126158912380874323733377575956476368006398880333167176528672041875948881414597099128809041 : Int) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 * 1048548011274 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) / q11EdgeS000G013082F01LogDown)) = N3.frac (-4621192042045259785765686064122457348164835120473875286277041119515126158912380874323733377575956476368006398880333167176528672041875948881414597099128809041) (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4621192042045259785765686064122457348164835120473875286277041119515126158912380874323733377575956476368006398880333167176528672041875948881414597099128809041 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000) * (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Int) = (265347910087693347309667553021629242412210618642115558104168152305792073159293207678413481750968517001177324237163252881334336487057603770663648076797227112879 : Int) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) / q11EdgeS000G013082F01LogDown)) + ((q11EdgeS000G013082F01LogK : Rat) * L2.hi)) = N3.frac (265347910087693347309667553021629242412210618642115558104168152305792073159293207678413481750968517001177324237163252881334336487057603770663648076797227112879) (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996310996872 : Int) * 6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 ≤ (17689860672506698988441062431031269386899926740277112539845602300034802281786807571511080620299853646529532345787801155497951208461202105621447058675986748319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5194916267820135623641979395742545541833284919547977338933231720056261659221820392126311250981605082134794867464604126392099091551586613441573007228921708544 rfl
  have hInt115 : (17689860672506698988441062431031269386899926740277112539845602300034802281786807571511080620299853646529532345787801155497951208461202105621447058675986748319 : Int) * 1099511627776 < ((2996310996872 : Int)+1) * 6491384747263666297730179946560417670726149558275759800424524865080886311384461743492582809361021799319413113646139659796004579218817024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1296468479443530674088200550817872128892864638727782461491293145024624652162641351366271558379416717184618246181535533403905487667230410558426992771078291455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogK : Rat) * L2.lo))) = N3.frac (2996310996872) 1099511627776 := root129_rdn_cert (2996310996872 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996310996874 : Int)-1) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 < (265347910087693347309667553021629242412210618642115558104168152305792073159293207678413481750968517001177324237163252881334336487057603770663648076797227112879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82656352707751171380571582760686290552491259786019305841435700730806885050942984220672637463686988067902191033825069041517426842075603429731039564750183727103 rfl
  have hInt119 : (265347910087693347309667553021629242412210618642115558104168152305792073159293207678413481750968517001177324237163252881334336487057603770663648076797227112879 : Int) * 1099511627776 ≤ (2996310996874 : Int) * 97370771208954994465952699198406265060892243374136397006367872976213294670766926152388742140415326989791196704692094896940068688282255360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14714418501203823085381116437719974508400983588117091164932172245406409619823941931716104676728338921889005670867025855422641846206651930268960435249816272896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) / q11EdgeS000G013082F01LogDown)) + ((q11EdgeS000G013082F01LogK : Rat) * L2.hi))) = N3.frac (2996310996874) 1099511627776 := root129_rup_cert (2996310996874 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082F01LogPositive.lo = N3.frac (374538874609) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G013082F01LogPositive.hi = N3.frac (1498155498437) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996310996872 : Int) * 137438953472 = (374538874609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogK : Rat) * L2.lo))) = q11EdgeS000G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996310996874 : Int) * 549755813888 = (1498155498437 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082F01LogY * q11EdgeS000G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F01LogY) * q11EdgeS000G013082F01LogP6) / ((1 : Rat) - (q11EdgeS000G013082F01LogY ^ 2))))) + ((q11EdgeS000G013082F01LogUp - q11EdgeS000G013082F01LogDown) / q11EdgeS000G013082F01LogDown)) + ((q11EdgeS000G013082F01LogK : Rat) * L2.hi))) = q11EdgeS000G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082F01LogValue : QI := ⟨((374538874609 : Rat) / 137438953472), ((1498155498437 : Rat) / 549755813888)⟩
theorem q11EdgeS000G013082F01LogValue_exact : logI q11EdgeS000G013082F01LogArgument = q11EdgeS000G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082F01LogArgument q11EdgeS000G013082F01LogK q11EdgeS000G013082F01LogPositive q11EdgeS000G013082F01LogValue q11EdgeS000G013082F01LogK_exact q11EdgeS000G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01LogArgument = N3.frac (2384633433638206261233486075309329155561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (2384633433638206261233486075309329155561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384633433638206261233486075309329155560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F01LogPositive.lo = N3.frac (374538874609) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G013082F01LogPositive.hi = N3.frac (1498155498437) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G013082F01LogValue.lo = N3.frac (374538874609) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G013082F01LogValue.hi = N3.frac (1498155498437) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374538874609 : Int) * 137438953472 = (374538874609 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G013082F01LogPositive.lo = q11EdgeS000G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1498155498437 : Int) * 549755813888 = (1498155498437 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G013082F01LogPositive.hi = q11EdgeS000G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082F01AtanMagnitude : Rat := ((48831809080256289581 : Rat) / 296404432500000000)
def q11EdgeS000G013082F01AtanReduced : Rat := ((296404432500000000 : Rat) / 48831809080256289581)
def q11EdgeS000G013082F01AtanRatio : Rat := ((296404432500000000 : Rat) / 48831809080256289581)
def q11EdgeS000G013082F01AtanDown : Rat := ((3336965455 : Rat) / 549755813888)
def q11EdgeS000G013082F01AtanUp : Rat := ((6673930911 : Rat) / 1099511627776)
def q11EdgeS000G013082F01AtanIndex : Nat := 0
theorem q11EdgeS000G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082F01AtanArgument = q11EdgeS000G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082F01AtanArgument = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (48831809080256289581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48831809080256289581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082F01AtanMagnitude = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48831809080256289581 : Int) * 296404432500000000 = (48831809080256289581 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082F01AtanArgument = q11EdgeS000G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082F01AtanMagnitude = q11EdgeS000G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G013082F01AtanMagnitude = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (48831809080256289581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48535404647756289580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (48831809080256289581 : Int) = (296404432500000000 : Int) * 1 * (48831809080256289581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082F01AtanMagnitude) = N3.frac (296404432500000000) (48831809080256289581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082F01AtanReduced = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hInt14 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 48831809080256289581 = (296404432500000000 : Int) * 48831809080256289581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082F01AtanMagnitude) = q11EdgeS000G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082F01AtanIndex_exact : atIdx q11EdgeS000G013082F01AtanReduced = q11EdgeS000G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G013082F01AtanReduced = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48831809080256289581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48831809080256289580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 48831809080256289581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46460573620256289580 rfl
  have hBridge13 : q11EdgeS000G013082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082F01AtanIndex]
theorem q11EdgeS000G013082F01AtanRatio_exact : (q11EdgeS000G013082F01AtanReduced - (q11EdgeS000G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082F01AtanReduced * ((q11EdgeS000G013082F01AtanIndex : Rat) / 4)) = q11EdgeS000G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G013082F01AtanReduced = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 48831809080256289581) * (48831809080256289581 : Int) = (296404432500000000 : Int) * 48831809080256289581 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082F01AtanReduced - ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (48831809080256289581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48831809080256289581 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082F01AtanReduced * ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082F01AtanReduced * ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (48831809080256289581 : Int) = (296404432500000000 : Int) * 48831809080256289581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F01AtanReduced - ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F01AtanReduced * ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (48831809080256289581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082F01AtanRatio = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hInt35 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48831809080256289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 48831809080256289581 = (296404432500000000 : Int) * 48831809080256289581 := rfl
  have hBridge38 : ((q11EdgeS000G013082F01AtanReduced - ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F01AtanReduced * ((q11EdgeS000G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082F01AtanDown_exact : rdn q11EdgeS000G013082F01AtanRatio = q11EdgeS000G013082F01AtanDown := by
  have hBridge1 : q11EdgeS000G013082F01AtanRatio = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hInt2 : 0 < (48831809080256289581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6673930910 : Int) * 48831809080256289581 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46155395363453151290 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((6673930910 : Int)+1) * 48831809080256289581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2676413716803138290 rfl
  have hBridge5 : (rdn q11EdgeS000G013082F01AtanRatio) = N3.frac (6673930910) 1099511627776 := root129_rdn_cert (6673930910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6673930910 : Int) * 549755813888 = (3336965455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082F01AtanRatio) = q11EdgeS000G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082F01AtanUp_exact : rup q11EdgeS000G013082F01AtanRatio = q11EdgeS000G013082F01AtanUp := by
  have hBridge1 : q11EdgeS000G013082F01AtanRatio = N3.frac (296404432500000000) (48831809080256289581) := rfl
  have hInt2 : 0 < (48831809080256289581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6673930911 : Int)-1) * 48831809080256289581 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46155395363453151289 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (6673930911 : Int) * 48831809080256289581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2676413716803138291 rfl
  have hBridge5 : (rup q11EdgeS000G013082F01AtanRatio) = N3.frac (6673930911) 1099511627776 := root129_rup_cert (6673930911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F01AtanUp = N3.frac (6673930911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6673930911 : Int) * 1099511627776 = (6673930911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082F01AtanRatio) = q11EdgeS000G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082F01AtanH0 : Rat := ((1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G013082F01AtanH1 : Rat := ((1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G013082F01AtanH2 : Rat := ((19131137401099167949086100714264173073606402704632919683600570486759553637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G013082F01AtanH3 : Rat := ((9042782249182119271433269114978371425259754835839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G013082F01AtanH4 : Rat := ((3324445785894199460228759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F01AtanP1 : Rat := ((11135338447863357025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G013082F01AtanP2 : Rat := ((123995762348463917157685465702616850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G013082F01AtanP3 : Rat := ((1380734779850977880611974748608555064829369298245469390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G013082F01AtanP4 : Rat := ((15374949080376741996371268513119962664844858431833951358947770032193562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G013082F01AtanP5 : Rat := ((171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G013082F01AtanP6 : Rat := ((1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G013082F01AtanH6_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 6 0 = q11EdgeS000G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082F01AtanH5_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 5 1 = q11EdgeS000G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11135338447863357025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH6)) = q11EdgeS000G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 5 0 q11EdgeS000G013082F01AtanH6 q11EdgeS000G013082F01AtanH5 q11EdgeS000G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_96a049ec87d6e6cf : q11EdgeS000G013082F01AtanH4 = N3.frac (3324445785894199460228759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanH4_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 4 2 = q11EdgeS000G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH4 = N3.frac (3324445785894199460228759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_96a049ec87d6e6cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11135338447863357025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-11135338447863357025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH5) = N3.frac (-11135338447863357025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-11135338447863357025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324445785894199460228759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH5)) = N3.frac (3324445785894199460228759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324445785894199460228759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324445785894199460228759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH5)) = q11EdgeS000G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 4 1 q11EdgeS000G013082F01AtanH5 q11EdgeS000G013082F01AtanH4 q11EdgeS000G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35acecf4b96781a5 : q11EdgeS000G013082F01AtanH3 = N3.frac (9042782249182119271433269114978371425259754835839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanH3_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 3 3 = q11EdgeS000G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH3 = N3.frac (9042782249182119271433269114978371425259754835839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35acecf4b96781a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH4 = N3.frac (3324445785894199460228759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_96a049ec87d6e6cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11135338447863357025 : Int) * (3324445785894199460228759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-37018828977504993147255350518536980189681975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH4) = N3.frac (-37018828977504993147255350518536980189681975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-37018828977504993147255350518536980189681975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042782249182119271433269114978371425259754835839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH4)) = N3.frac (9042782249182119271433269114978371425259754835839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042782249182119271433269114978371425259754835839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042782249182119271433269114978371425259754835839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH4)) = q11EdgeS000G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 3 2 q11EdgeS000G013082F01AtanH4 q11EdgeS000G013082F01AtanH3 q11EdgeS000G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e48471cfa6a3c9b6 : q11EdgeS000G013082F01AtanH2 = N3.frac (19131137401099167949086100714264173073606402704632919683600570486759553637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanH2_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 2 4 = q11EdgeS000G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH2 = N3.frac (19131137401099167949086100714264173073606402704632919683600570486759553637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e48471cfa6a3c9b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH3 = N3.frac (9042782249182119271433269114978371425259754835839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35acecf4b96781a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11135338447863357025 : Int) * (9042782249182119271433269114978371425259754835839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-100694440854973936608507193548296117614273244678369461989332322418975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH3) = N3.frac (-100694440854973936608507193548296117614273244678369461989332322418975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-100694440854973936608507193548296117614273244678369461989332322418975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131137401099167949086100714264173073606402704632919683600570486759553637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH3)) = N3.frac (19131137401099167949086100714264173073606402704632919683600570486759553637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131137401099167949086100714264173073606402704632919683600570486759553637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131137401099167949086100714264173073606402704632919683600570486759553637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH3)) = q11EdgeS000G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 2 3 q11EdgeS000G013082F01AtanH3 q11EdgeS000G013082F01AtanH2 q11EdgeS000G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd6f94c929bfad4d : q11EdgeS000G013082F01AtanH1 = N3.frac (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanH1_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 1 5 = q11EdgeS000G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH1 = N3.frac (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd6f94c929bfad4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH2 = N3.frac (19131137401099167949086100714264173073606402704632919683600570486759553637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e48471cfa6a3c9b6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11135338447863357025 : Int) * (19131137401099167949086100714264173073606402704632919683600570486759553637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-42606337970763245358929561033471667024541805702235533086936867837488898376479262371473649985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH2) = N3.frac (-42606337970763245358929561033471667024541805702235533086936867837488898376479262371473649985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-42606337970763245358929561033471667024541805702235533086936867837488898376479262371473649985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH2)) = N3.frac (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH2)) = q11EdgeS000G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 1 4 q11EdgeS000G013082F01AtanH2 q11EdgeS000G013082F01AtanH1 q11EdgeS000G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4bc9279257dca6f6 : q11EdgeS000G013082F01AtanH0 = N3.frac (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanH0_exact : hsum (-q11EdgeS000G013082F01AtanDown ^ 2) 0 6 = q11EdgeS000G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge8 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (-11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F01AtanH0 = N3.frac (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bc9279257dca6f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F01AtanH1 = N3.frac (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd6f94c929bfad4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11135338447863357025 : Int) * (1927351945606287943915773938115398319244009617039558662348813888940493591786498392047410721984191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-21461716222473943708724503843409483064780844662650852284803301296405117859211663909905567346235926348376750238791775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH1) = N3.frac (-21461716222473943708724503843409483064780844662650852284803301296405117859211663909905567346235926348376750238791775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-21461716222473943708724503843409483064780844662650852284803301296405117859211663909905567346235926348376750238791775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH1)) = N3.frac (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F01AtanDown ^ 2)) * q11EdgeS000G013082F01AtanH1)) = q11EdgeS000G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F01AtanDown ^ 2) 0 5 q11EdgeS000G013082F01AtanH1 q11EdgeS000G013082F01AtanH0 q11EdgeS000G013082F01AtanH1_exact hBridge33
theorem q11EdgeS000G013082F01AtanP0_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_043e44d461e2ba03 : q11EdgeS000G013082F01AtanP1 = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP1_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP1 = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_043e44d461e2ba03
  have hBridge2 : q11EdgeS000G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP0 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11135338447863357025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (11135338447863357025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP0 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 0 q11EdgeS000G013082F01AtanP0 q11EdgeS000G013082F01AtanP1 q11EdgeS000G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc8b1943ec64f91c : q11EdgeS000G013082F01AtanP2 = N3.frac (123995762348463917157685465702616850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP2_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP2 = N3.frac (123995762348463917157685465702616850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc8b1943ec64f91c
  have hBridge2 : q11EdgeS000G013082F01AtanP1 = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_043e44d461e2ba03
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11135338447863357025 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (123995762348463917157685465702616850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP1 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (123995762348463917157685465702616850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123995762348463917157685465702616850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (123995762348463917157685465702616850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP1 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 1 q11EdgeS000G013082F01AtanP1 q11EdgeS000G013082F01AtanP2 q11EdgeS000G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b0ebd91b71fac59a : q11EdgeS000G013082F01AtanP3 = N3.frac (1380734779850977880611974748608555064829369298245469390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP3_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP3 = N3.frac (1380734779850977880611974748608555064829369298245469390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0ebd91b71fac59a
  have hBridge2 : q11EdgeS000G013082F01AtanP2 = N3.frac (123995762348463917157685465702616850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc8b1943ec64f91c
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123995762348463917157685465702616850625 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1380734779850977880611974748608555064829369298245469390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP2 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (1380734779850977880611974748608555064829369298245469390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1380734779850977880611974748608555064829369298245469390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1380734779850977880611974748608555064829369298245469390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP2 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 2 q11EdgeS000G013082F01AtanP2 q11EdgeS000G013082F01AtanP3 q11EdgeS000G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85ed522bed721905 : q11EdgeS000G013082F01AtanP4 = N3.frac (15374949080376741996371268513119962664844858431833951358947770032193562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP4_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP4 = N3.frac (15374949080376741996371268513119962664844858431833951358947770032193562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85ed522bed721905
  have hBridge2 : q11EdgeS000G013082F01AtanP3 = N3.frac (1380734779850977880611974748608555064829369298245469390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0ebd91b71fac59a
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1380734779850977880611974748608555064829369298245469390625 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15374949080376741996371268513119962664844858431833951358947770032193562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP3 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (15374949080376741996371268513119962664844858431833951358947770032193562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15374949080376741996371268513119962664844858431833951358947770032193562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15374949080376741996371268513119962664844858431833951358947770032193562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP3 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 3 q11EdgeS000G013082F01AtanP3 q11EdgeS000G013082F01AtanP4 q11EdgeS000G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc85ad8524df156e : q11EdgeS000G013082F01AtanP5 = N3.frac (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP5_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP5 = N3.frac (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc85ad8524df156e
  have hBridge2 : q11EdgeS000G013082F01AtanP4 = N3.frac (15374949080376741996371268513119962664844858431833951358947770032193562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85ed522bed721905
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15374949080376741996371268513119962664844858431833951358947770032193562890625 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP4 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP4 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 4 q11EdgeS000G013082F01AtanP4 q11EdgeS000G013082F01AtanP5 q11EdgeS000G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46aa7e45996ab616 : q11EdgeS000G013082F01AtanP6 = N3.frac (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanP6_exact : (q11EdgeS000G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G013082F01AtanP6 = N3.frac (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46aa7e45996ab616
  have hBridge2 : q11EdgeS000G013082F01AtanP5 = N3.frac (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc85ad8524df156e
  have hBridge3 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3336965455 : Int) * (3336965455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11135338447863357025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F01AtanDown ^ 2) = (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanDown) := pow_two q11EdgeS000G013082F01AtanDown
  have hBridge10 : (q11EdgeS000G013082F01AtanDown ^ 2) = N3.frac (11135338447863357025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171205261628660498694353070609484903364014951820704256349473326643655262467267807040775400390625 : Int) * (11135338447863357025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F01AtanP5 * (q11EdgeS000G013082F01AtanDown ^ 2)) = N3.frac (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F01AtanP5 * (q11EdgeS000G013082F01AtanDown ^ 2)) = q11EdgeS000G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F01AtanDown ^ 2) 5 q11EdgeS000G013082F01AtanP5 q11EdgeS000G013082F01AtanP6 q11EdgeS000G013082F01AtanP5_exact hBridge19
def q11EdgeS000G013082F01AtanSeries : QI := ⟨((22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Rat) / (9009 * 2 ^ 507)), ((22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G013082F01AtanShifted : QI := ⟨((22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Rat) / (9009 * 2 ^ 507)), ((22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G013082F01AtanPositive : QI := ⟨((563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G013082F01AtanValue : QI := ⟨((860217488615 : Rat) / 549755813888), ((107527186077 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_71d5b25803fcf5b6 : q11EdgeS000G013082F01AtanSeries.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e9c70ef310169b7 : q11EdgeS000G013082F01AtanSeries.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanSeries_exact : atser q11EdgeS000G013082F01AtanRatio = q11EdgeS000G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082F01AtanRatio q11EdgeS000G013082F01AtanDown q11EdgeS000G013082F01AtanUp q11EdgeS000G013082F01AtanH0 q11EdgeS000G013082F01AtanP6 q11EdgeS000G013082F01AtanSeries
    q11EdgeS000G013082F01AtanDown_exact q11EdgeS000G013082F01AtanUp_exact q11EdgeS000G013082F01AtanH0_exact q11EdgeS000G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01AtanDown = N3.frac (3336965455) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082F01AtanUp = N3.frac (6673930911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082F01AtanH0 = N3.frac (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bc9279257dca6f6
  have hBridge7 : q11EdgeS000G013082F01AtanP6 = N3.frac (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46aa7e45996ab616
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3336965455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3336965455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3336965455 : Int) * (1747536317106265468079291262017726149999831815279020839764557905763809846891585073373535631369309542574707187875849111457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (5831468321541533431040000142236505760199587023396033728519420064880978848266058520041128713091000290773649642681903313724453717935 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) = N3.frac (5831468321541533431040000142236505760199587023396033728519420064880978848266058520041128713091000290773649642681903313724453717935) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3336965455 : Int) * (1906428532290128353565490031838076018636415152242709197204275762542802564373562733315858106426543284233808837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) = N3.frac (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat)) = N3.frac (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5831468321541533431040000142236505760199587023396033728519420064880978848266058520041128713091000290773649642681903313724453717935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) - ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat))) = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5831468321541533431040000142236505760199587023396033728519420064880978848266058520041128713091000290773649642681903313724453717935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6361686154678510353364066316390509827853653568072486366681450797899115116199992556350396104827088434550466235114710693359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22911891015573118674148131370727996485084223411039563278113615845188394983625023382464400341782874774009053558075310337819532139542302630037712569819063195 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) + ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat))) = N3.frac (22911891015573118674148131370727996485084223411039563278113615845188394983625023382464400341782874774009053558075310337819532139542302630037712569819063195) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6673930911 : Int) * 549755813888 - (3336965455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G013082F01AtanUp - q11EdgeS000G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((22911891015573118674148131370727996485084223411039563278113615845188394983625023382464400341782874774009053558075310337819532139542302630037712569819063195 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) + ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F01AtanUp - q11EdgeS000G013082F01AtanDown)) = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082F01AtanSeries.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71d5b25803fcf5b6
  have hBridge52 : q11EdgeS000G013082F01AtanSeries.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e9c70ef310169b7
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) - ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat))) = q11EdgeS000G013082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanH0) + ((q11EdgeS000G013082F01AtanDown * q11EdgeS000G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F01AtanUp - q11EdgeS000G013082F01AtanDown)) = q11EdgeS000G013082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_943e70b8c936b46d : q11EdgeS000G013082F01AtanShifted.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25e77f98ff5f1e3d : q11EdgeS000G013082F01AtanShifted.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanShifted_exact : atanS q11EdgeS000G013082F01AtanReduced = q11EdgeS000G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082F01AtanReduced q11EdgeS000G013082F01AtanRatio q11EdgeS000G013082F01AtanIndex q11EdgeS000G013082F01AtanSeries q11EdgeS000G013082F01AtanShifted
    q11EdgeS000G013082F01AtanIndex_exact q11EdgeS000G013082F01AtanRatio_exact q11EdgeS000G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01AtanSeries.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71d5b25803fcf5b6
  have hBridge5 : q11EdgeS000G013082F01AtanSeries.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e9c70ef310169b7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082F01AtanSeries.lo) = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082F01AtanSeries.hi) = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082F01AtanShifted.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_943e70b8c936b46d
  have hBridge17 : q11EdgeS000G013082F01AtanShifted.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25e77f98ff5f1e3d
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082F01AtanSeries.lo) = q11EdgeS000G013082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082F01AtanSeries.hi) = q11EdgeS000G013082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b46c5331da8ac2be : q11EdgeS000G013082F01AtanPositive.lo = N3.frac (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c23f5eacef5b3ce : q11EdgeS000G013082F01AtanPositive.hi = N3.frac (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F01AtanPositive_exact : atanP q11EdgeS000G013082F01AtanMagnitude = q11EdgeS000G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082F01AtanMagnitude q11EdgeS000G013082F01AtanReduced q11EdgeS000G013082F01AtanShifted q11EdgeS000G013082F01AtanPositive
    q11EdgeS000G013082F01AtanReduced_exact q11EdgeS000G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01AtanMagnitude = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (48831809080256289581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48535404647756289580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082F01AtanShifted.lo = N3.frac (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_943e70b8c936b46d
  have hBridge24 : q11EdgeS000G013082F01AtanShifted.hi = N3.frac (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25e77f98ff5f1e3d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (22911891019006203719289339135927802325319408377896145390817317639388852142959126653341752450140276834860982167472146375719038031347123285908648624790299547 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F01AtanShifted.hi) = N3.frac (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (22911891015573118674148131361910699474699808061276967363596369223783231138276557278243909535894701222955863874973661336529187569255356428168723548822969445 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F01AtanShifted.lo) = N3.frac (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082F01AtanPositive.lo = N3.frac (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b46c5331da8ac2be
  have hBridge46 : q11EdgeS000G013082F01AtanPositive.hi = N3.frac (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c23f5eacef5b3ce
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F01AtanShifted.hi) = q11EdgeS000G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F01AtanShifted.lo) = q11EdgeS000G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082F01AtanValue_exact : atanI q11EdgeS000G013082F01AtanArgument = q11EdgeS000G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082F01AtanArgument q11EdgeS000G013082F01AtanMagnitude q11EdgeS000G013082F01AtanPositive q11EdgeS000G013082F01AtanValue
    q11EdgeS000G013082F01AtanMagnitude_exact q11EdgeS000G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01AtanArgument = N3.frac (48831809080256289581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (48831809080256289581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48831809080256289581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F01AtanPositive.lo = N3.frac (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b46c5331da8ac2be
  have hBridge10 : q11EdgeS000G013082F01AtanPositive.hi = N3.frac (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c23f5eacef5b3ce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720434977230 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74837571410432617576947919080468276173452176154301459515854976081324906895309578938667618690359612176954535216118228718374678438595835321842264307887185742201263275114496 rfl
  have hInt13 : (563278159281433201823596060714494152321683444212787347166867728995208848889191102639623772636511887087414577988431763247804607498773984254675857258008492102978910393851221 : Int) * 1099511627776 < ((1720434977230 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285147487018966089783267241792576655007208568386738221739698880549266760241039457498629503645627577175735139311533000282138483966456429155909648595588014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G013082F01AtanPositive.lo) = N3.frac (1720434977230) 1099511627776 := root129_rdn_cert (1720434977230 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720434977232 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74837573389471406345241735589255364718295241340556062652222314374847307986901988921510833591583028378763416279115462550122402097499362166304576119326527210190240871350271 rfl
  have hInt17 : (563278159281760606328754942131329971737640594571273510889392903561382295758592438490683858630488841735763279623795102690279368209487093043429560333900877038915948766962347 : Int) * 1099511627776 ≤ (1720434977232 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285147485039927301014973425283789566462365503200483618603331542255744359149447047515786288744404160973926258248535766450390760307552902311447336784148672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G013082F01AtanPositive.hi) = N3.frac (1720434977232) 1099511627776 := root129_rup_cert (1720434977232 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082F01AtanValue.lo = N3.frac (860217488615) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G013082F01AtanValue.hi = N3.frac (107527186077) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720434977230 : Int) * 549755813888 = (860217488615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082F01AtanPositive.lo) = q11EdgeS000G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720434977232 : Int) * 68719476736 = (107527186077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082F01AtanPositive.hi) = q11EdgeS000G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082F01 : EV := ⟨⟨((1597944342277 : Rat) / 1099511627776), ((798972171141 : Rat) / 549755813888)⟩, ⟨((374538874609 : Rat) / 274877906944), ((1498155498437 : Rat) / 1099511627776)⟩, ⟨((860217488615 : Rat) / 549755813888), ((107527186077 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G013082F01AtU_exact : edge q11EdgeS000G013082F01U q11EdgeS000G013082Y = q11EdgeS000G013082F01 := by
  refine q11Edge082_exact q11EdgeS000G013082F01U q11EdgeS000G013082Y q11EdgeS000G013082F01LogArgument q11EdgeS000G013082F01AtanArgument q11EdgeS000G013082F01LogValue q11EdgeS000G013082F01AtanValue q11EdgeS000G013082F01
    q11EdgeS000G013082F01LogArgument_exact q11EdgeS000G013082F01AtanArgument_exact q11EdgeS000G013082F01LogValue_exact q11EdgeS000G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F01U = N3.frac (48831809080256289581) (12501340258005845000) := rfl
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
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (48831809080256289581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48831809080256289581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082F01LogValue.lo = N3.frac (374538874609) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G013082F01LogValue.hi = N3.frac (1498155498437) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374538874609 : Int) * (274877906944 : Int) = (374538874609 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) = N3.frac (374538874609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1498155498437 : Int) * (1099511627776 : Int) = (1498155498437 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) = N3.frac (1498155498437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082F01AtanValue.lo = N3.frac (860217488615) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G013082F01AtanValue.hi = N3.frac (107527186077) (68719476736) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374538874609 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99660967665 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (99660967665) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687268448823082322583617536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48831809080256289581 : Int) * (99660967665 : Int) * (687268448823082322583617536000 : Int) = (973325069154175093168983479673 : Int) * 12501340258005845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (973325069154175093168983479673) (687268448823082322583617536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (860217488615 : Int) * (42954278051442645161476096 : Int) = (1593576728371901787421875 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.lo) = N3.frac (1593576728371901787421875) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687268448823082322583617536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687268448823082322583617536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((973325069154175093168983479673 : Int) * 42954278051442645161476096 + (1593576728371901787421875 : Int) * 687268448823082322583617536000) * (687268448823082322583617536000 : Int) = (998822296808125521767733479673 : Int) * 687268448823082322583617536000 * 42954278051442645161476096 := rfl
  have hBridge57 : ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.lo)) = N3.frac (998822296808125521767733479673) (687268448823082322583617536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1498155498437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398643870661 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (398643870661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (48831809080256289581 : Int) * (398643870661 : Int) * (13745368976461646451672350720000 : Int) = (19466501383132333672459925883041 : Int) * 12501340258005845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (19466501383132333672459925883041) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5369284756430330645184512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (107527186077 : Int) * (5369284756430330645184512 : Int) = (199197091046719289390625 : Int) * 2500268051601169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.hi) = N3.frac (199197091046719289390625) (5369284756430330645184512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5369284756430330645184512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((19466501383132333672459925883041 : Int) * 5369284756430330645184512 + (199197091046719289390625 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (19976445936211935053299925883041 : Int) * 13745368976461646451672350720000 * 5369284756430330645184512 := rfl
  have hBridge77 : ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.hi)) = N3.frac (19976445936211935053299925883041) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687268448823082322583617536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1597944342277 : Int) * 687268448823082322583617536000 ≤ (998822296808125521767733479673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130784885465692330549468725248 rfl
  have hInt80 : (998822296808125521767733479673 : Int) * 1099511627776 < ((1597944342277 : Int)+1) * 687268448823082322583617536000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556483563357389992034148810751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.lo))) = N3.frac (1597944342277) 1099511627776 := root129_rdn_cert (1597944342277 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1597944342282 : Int)-1) * 13745368976461646451672350720000 < (19976445936211935053299925883041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1977163932662904219007310626815 rfl
  have hInt84 : (19976445936211935053299925883041 : Int) * 1099511627776 ≤ (1597944342282 : Int) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11768205043798742232665040093184 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.hi))) = N3.frac (1597944342282) 1099511627776 := root129_rup_cert (1597944342282 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082F01.g.lo = N3.frac (1597944342277) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1597944342277 : Int) * 1099511627776 = (1597944342277 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.lo))) = q11EdgeS000G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082F01.g.hi = N3.frac (798972171141) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1597944342282 : Int) * 549755813888 = (798972171141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F01AtanValue.hi))) = q11EdgeS000G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082F01.l.lo = N3.frac (374538874609) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374538874609 : Int) * 274877906944 = (374538874609 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.lo) = q11EdgeS000G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082F01.l.hi = N3.frac (1498155498437) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1498155498437 : Int) * 1099511627776 = (1498155498437 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F01LogValue.hi) = q11EdgeS000G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082F01.a.lo = N3.frac (860217488615) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860217488615 : Int) * 549755813888 = (860217488615 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G013082F01AtanValue.lo = q11EdgeS000G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082F01.a.hi = N3.frac (107527186077) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107527186077 : Int) * 68719476736 = (107527186077 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G013082F01AtanValue.hi = q11EdgeS000G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082F01_exact : edge (q11EdgeS000G013082X + frequencyEdge 1) q11EdgeS000G013082Y = q11EdgeS000G013082F01 := by
  rw [q11EdgeS000G013082F01U_exact]
  exact q11EdgeS000G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
