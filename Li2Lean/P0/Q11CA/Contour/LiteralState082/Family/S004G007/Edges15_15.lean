/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G007.Coordinates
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
def q11EdgeS004G007082E2U : Rat := ((42576525141538843841 : Rat) / 217999941800047045000)
def q11EdgeS004G007082E2LogArgument : Rat := ((20691459451853431003468109365846983633281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082E2AtanArgument : Rat := ((42576525141538843841 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082E2U_exact : q11EdgeS004G007082X - 2 = q11EdgeS004G007082E2U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 1 - (2 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (42576525141538843841 : Int) * 217999941800047045000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082X - (2 : Rat)) = N3.frac (42576525141538843841) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082E2U = N3.frac (42576525141538843841) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42576525141538843841 : Int) * 217999941800047045000 = (42576525141538843841 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - (2 : Rat)) = q11EdgeS004G007082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082E2LogArgument_exact : q11EdgeS004G007082E2U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082E2LogArgument := by
  have hBridge1 : q11EdgeS004G007082E2U = N3.frac (42576525141538843841) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42576525141538843841 : Int) * (42576525141538843841 : Int) * (47523974624823898854523964213232025000000 : Int) = (1812760493128089266568109365846983633281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082E2U * q11EdgeS004G007082E2U) = N3.frac (1812760493128089266568109365846983633281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2U ^ 2) = (q11EdgeS004G007082E2U * q11EdgeS004G007082E2U) := pow_two q11EdgeS004G007082E2U
  have hBridge8 : (q11EdgeS004G007082E2U ^ 2) = N3.frac (1812760493128089266568109365846983633281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1812760493128089266568109365846983633281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082E2U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082E2LogArgument = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 = (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082E2U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082E2AtanArgument_exact : q11EdgeS004G007082E2U / q11EdgeS004G007082Y = q11EdgeS004G007082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G007082E2U = N3.frac (42576525141538843841) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42576525141538843841 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (42576525141538843841 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082E2U / q11EdgeS004G007082Y) = N3.frac (42576525141538843841) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082E2AtanArgument = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42576525141538843841 : Int) * 137399777870000000000 = (42576525141538843841 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082E2U / q11EdgeS004G007082Y) = q11EdgeS004G007082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082E2LogK : Int := -1
def q11EdgeS004G007082E2LogDown : Rat := ((957432556623 : Rat) / 1099511627776)
def q11EdgeS004G007082E2LogUp : Rat := ((59839534789 : Rat) / 68719476736)
def q11EdgeS004G007082E2LogY : Rat := ((-142079071153 : Rat) / 2056944184399)
theorem q11EdgeS004G007082E2LogK_exact : logRed q11EdgeS004G007082E2LogArgument = q11EdgeS004G007082E2LogK := by
  have hBridge1 : q11EdgeS004G007082E2LogArgument = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22469673867572360149337010778337115866879 : Int) * 20691459451853431003468109365846983633281 + (9783069480143822459094318006287450508854 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082E2LogArgument.num = (20691459451853431003468109365846983633281 : Int) ∧ q11EdgeS004G007082E2LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-22469673867572360149337010778337115866879) (9783069480143822459094318006287450508854) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 20691459451853431003468109365846983633281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (20691459451853431003468109365846983633281 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 20691459451853431003468109365846983633281 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20691459451853431003468109365846983633281 : Int) * 4 * (11880993656205974713630991053308006250000 : Int) = (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G007082E2LogArgument / pow2z (-2 : Int)) = N3.frac (20691459451853431003468109365846983633281) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (11880993656205974713630991053308006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11880993656205974713630991053308006249999 rfl
  have hInt42 : (4 : Int) * 11880993656205974713630991053308006250000 < (20691459451853431003468109365846983633281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14550403730736394155880363884308925899842 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G007082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20691459451853431003468109365846983633281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G007082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G007082E2LogDown_exact : rdn (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK) = q11EdgeS004G007082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G007082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G007082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G007082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G007082E2LogArgument = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := rfl
  have hInt11 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23761987312411949427261982106616012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20691459451853431003468109365846983633281 : Int) * 2 * (23761987312411949427261982106616012500000 : Int) = (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK) = N3.frac (20691459451853431003468109365846983633281) (23761987312411949427261982106616012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (23761987312411949427261982106616012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (957432556623 : Int) * 23761987312411949427261982106616012500000 ≤ (20691459451853431003468109365846983633281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2605262074905926999759864743697170113056 rfl
  have hInt19 : (20691459451853431003468109365846983633281 : Int) * 1099511627776 < ((957432556623 : Int)+1) * 23761987312411949427261982106616012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21156725237506022427502117362918842386943 rfl
  have hBridge20 : (rdn (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK)) = N3.frac (957432556623) 1099511627776 := root129_rdn_cert (957432556623 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G007082E2LogDown = N3.frac (957432556623) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957432556623 : Int) * 1099511627776 = (957432556623 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK)) = q11EdgeS004G007082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G007082E2LogUp_exact : rup (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK) = q11EdgeS004G007082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G007082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G007082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G007082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G007082E2LogArgument = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := rfl
  have hInt18 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23761987312411949427261982106616012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20691459451853431003468109365846983633281 : Int) * 2 * (23761987312411949427261982106616012500000 : Int) = (20691459451853431003468109365846983633281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK) = N3.frac (20691459451853431003468109365846983633281) (23761987312411949427261982106616012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (23761987312411949427261982106616012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((957432556624 : Int)-1) * 23761987312411949427261982106616012500000 < (20691459451853431003468109365846983633281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2605262074905926999759864743697170113055 rfl
  have hInt26 : (20691459451853431003468109365846983633281 : Int) * 1099511627776 ≤ (957432556624 : Int) * 23761987312411949427261982106616012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21156725237506022427502117362918842386944 rfl
  have hBridge27 : (rup (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK)) = N3.frac (957432556624) 1099511627776 := root129_rup_cert (957432556624 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G007082E2LogUp = N3.frac (59839534789) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (957432556624 : Int) * 68719476736 = (59839534789 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G007082E2LogArgument / pow2z q11EdgeS004G007082E2LogK)) = q11EdgeS004G007082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G007082E2LogY_exact : logCoordinate q11EdgeS004G007082E2LogDown = q11EdgeS004G007082E2LogY := by
  have hBridge1 : q11EdgeS004G007082E2LogDown = N3.frac (957432556623) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((957432556623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142079071153 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082E2LogDown - (1 : Rat)) = N3.frac (-142079071153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((957432556623 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2056944184399 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082E2LogDown + (1 : Rat)) = N3.frac (2056944184399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142079071153 : Int) * 1099511627776 * (2056944184399 : Int) = (-142079071153 : Int) * 1099511627776 * (2056944184399 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082E2LogDown - (1 : Rat)) / (q11EdgeS004G007082E2LogDown + (1 : Rat))) = N3.frac (-142079071153) (2056944184399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082E2LogDown = ((q11EdgeS004G007082E2LogDown - (1 : Rat)) / (q11EdgeS004G007082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082E2LogDown = N3.frac (-142079071153) (2056944184399) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt23 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142079071153 : Int) * 2056944184399 = (-142079071153 : Int) * 2056944184399 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082E2LogDown = q11EdgeS004G007082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082E2LogH0 : Rat := ((4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668 : Rat) / 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465)
def q11EdgeS004G007082E2LogH1 : Rat := ((371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267 : Rat) / 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465)
def q11EdgeS004G007082E2LogH2 : Rat := ((52668541210838380624669581239617977020041267207824664803186609107777801212768 : Rat) / 262444987239921634501260664439140277284410139610203269558476744728363842327465)
def q11EdgeS004G007082E2LogH3 : Rat := ((1778853161741433647049177026528865291317519856488495 : Rat) / 12405756807502456687119065834943474594611560243723893)
def q11EdgeS004G007082E2LogH4 : Rat := ((46722891317198833595647892 : Rat) / 418870918395553864184128899)
def q11EdgeS004G007082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082E2LogP1 : Rat := ((20186462459699236749409 : Rat) / 4231019377732867314991201)
def q11EdgeS004G007082E2LogP2 : Rat := ((407493266636846559465284869905186064661849281 : Rat) / 17901524974751019750532562532385966225990707422401)
def q11EdgeS004G007082E2LogP3 : Rat := ((8225847529544914525958487637988548597319058794308118355021123824929 : Rat) / 75741699059140442857506685263821147845428611720116383710960099488705293601)
def q11EdgeS004G007082E2LogP4 : Rat := ((166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961 : Rat) / 320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801)
def q11EdgeS004G007082E2LogP5 : Rat := ((3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049 : Rat) / 1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001)
def q11EdgeS004G007082E2LogP6 : Rat := ((67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041 : Rat) / 5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201)
theorem q11EdgeS004G007082E2LogH6_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 6 0 = q11EdgeS004G007082E2LogH6 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082E2LogH5_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 5 1 = q11EdgeS004G007082E2LogH5 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4231019377732867314991201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH6)) = q11EdgeS004G007082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 5 0 q11EdgeS004G007082E2LogH6 q11EdgeS004G007082E2LogH5 q11EdgeS004G007082E2LogH6_exact hBridge32
theorem q11EdgeS004G007082E2LogH4_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 4 2 = q11EdgeS004G007082E2LogH4 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH4 = N3.frac (46722891317198833595647892) (418870918395553864184128899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46541213155061540464903211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (1 : Int) * (46541213155061540464903211 : Int) = (20186462459699236749409 : Int) * 4231019377732867314991201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH5) = N3.frac (20186462459699236749409) (46541213155061540464903211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46541213155061540464903211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418870918395553864184128899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46541213155061540464903211 + (20186462459699236749409 : Int) * 9) * (418870918395553864184128899 : Int) = (46722891317198833595647892 : Int) * 9 * 46541213155061540464903211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH5)) = N3.frac (46722891317198833595647892) (418870918395553864184128899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418870918395553864184128899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418870918395553864184128899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46722891317198833595647892 : Int) * 418870918395553864184128899 = (46722891317198833595647892 : Int) * 418870918395553864184128899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH5)) = q11EdgeS004G007082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 4 1 q11EdgeS004G007082E2LogH5 q11EdgeS004G007082E2LogH4 q11EdgeS004G007082E2LogH5_exact hBridge32
theorem q11EdgeS004G007082E2LogH3_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 3 3 = q11EdgeS004G007082E2LogH3 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH3 = N3.frac (1778853161741433647049177026528865291317519856488495) (12405756807502456687119065834943474594611560243723893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH4 = N3.frac (46722891317198833595647892) (418870918395553864184128899) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (418870918395553864184128899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1772250972500350955302723690706210656373080034817699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (46722891317198833595647892 : Int) * (1772250972500350955302723690706210656373080034817699 : Int) = (943169891583241678064762260379233563491403095828 : Int) * 4231019377732867314991201 * 418870918395553864184128899 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH4) = N3.frac (943169891583241678064762260379233563491403095828) (1772250972500350955302723690706210656373080034817699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1772250972500350955302723690706210656373080034817699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12405756807502456687119065834943474594611560243723893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1772250972500350955302723690706210656373080034817699 + (943169891583241678064762260379233563491403095828 : Int) * 7) * (12405756807502456687119065834943474594611560243723893 : Int) = (1778853161741433647049177026528865291317519856488495 : Int) * 7 * 1772250972500350955302723690706210656373080034817699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH4)) = N3.frac (1778853161741433647049177026528865291317519856488495) (12405756807502456687119065834943474594611560243723893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12405756807502456687119065834943474594611560243723893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12405756807502456687119065834943474594611560243723893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1778853161741433647049177026528865291317519856488495 : Int) * 12405756807502456687119065834943474594611560243723893 = (1778853161741433647049177026528865291317519856488495 : Int) * 12405756807502456687119065834943474594611560243723893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH4)) = q11EdgeS004G007082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 3 2 q11EdgeS004G007082E2LogH4 q11EdgeS004G007082E2LogH3 q11EdgeS004G007082E2LogH4_exact hBridge32
theorem q11EdgeS004G007082E2LogH2_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 2 4 = q11EdgeS004G007082E2LogH2 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH2 = N3.frac (52668541210838380624669581239617977020041267207824664803186609107777801212768) (262444987239921634501260664439140277284410139610203269558476744728363842327465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH3 = N3.frac (1778853161741433647049177026528865291317519856488495) (12405756807502456687119065834943474594611560243723893) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12405756807502456687119065834943474594611560243723893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52488997447984326900252132887828055456882027922040653911695348945672768465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (1778853161741433647049177026528865291317519856488495 : Int) * (52488997447984326900252132887828055456882027922040653911695348945672768465493 : Int) = (35908752570810744883489670357984312631847857156802178298252032421006549455 : Int) * 4231019377732867314991201 * 12405756807502456687119065834943474594611560243723893 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH3) = N3.frac (35908752570810744883489670357984312631847857156802178298252032421006549455) (52488997447984326900252132887828055456882027922040653911695348945672768465493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52488997447984326900252132887828055456882027922040653911695348945672768465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262444987239921634501260664439140277284410139610203269558476744728363842327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52488997447984326900252132887828055456882027922040653911695348945672768465493 + (35908752570810744883489670357984312631847857156802178298252032421006549455 : Int) * 5) * (262444987239921634501260664439140277284410139610203269558476744728363842327465 : Int) = (52668541210838380624669581239617977020041267207824664803186609107777801212768 : Int) * 5 * 52488997447984326900252132887828055456882027922040653911695348945672768465493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH3)) = N3.frac (52668541210838380624669581239617977020041267207824664803186609107777801212768) (262444987239921634501260664439140277284410139610203269558476744728363842327465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262444987239921634501260664439140277284410139610203269558476744728363842327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262444987239921634501260664439140277284410139610203269558476744728363842327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52668541210838380624669581239617977020041267207824664803186609107777801212768 : Int) * 262444987239921634501260664439140277284410139610203269558476744728363842327465 = (52668541210838380624669581239617977020041267207824664803186609107777801212768 : Int) * 262444987239921634501260664439140277284410139610203269558476744728363842327465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH3)) = q11EdgeS004G007082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 2 3 q11EdgeS004G007082E2LogH3 q11EdgeS004G007082E2LogH2 q11EdgeS004G007082E2LogH3_exact hBridge32
theorem q11EdgeS004G007082E2LogH1_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 1 5 = q11EdgeS004G007082E2LogH1 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH1 = N3.frac (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267) (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH2 = N3.frac (52668541210838380624669581239617977020041267207824664803186609107777801212768) (262444987239921634501260664439140277284410139610203269558476744728363842327465) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262444987239921634501260664439140277284410139610203269558476744728363842327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (52668541210838380624669581239617977020041267207824664803186609107777801212768 : Int) * (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) = (1063191529959711153948626057160450421477259454101994463233221612592659286392465566935977274307254112 : Int) * 4231019377732867314991201 * 262444987239921634501260664439140277284410139610203269558476744728363842327465 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH2) = N3.frac (1063191529959711153948626057160450421477259454101994463233221612592659286392465566935977274307254112) (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 + (1063191529959711153948626057160450421477259454101994463233221612592659286392465566935977274307254112 : Int) * 3) * (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) = (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267 : Int) * 3 * 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH2)) = N3.frac (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267) (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267 : Int) * 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 = (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267 : Int) * 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH2)) = q11EdgeS004G007082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 1 4 q11EdgeS004G007082E2LogH2 q11EdgeS004G007082E2LogH1 q11EdgeS004G007082E2LogH2_exact hBridge32
theorem q11EdgeS004G007082E2LogH0_exact : hsum (q11EdgeS004G007082E2LogY ^ 2) 0 6 = q11EdgeS004G007082E2LogH0 := by
  have hBridge1 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt2 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge6 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge8 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E2LogH0 = N3.frac (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668) (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E2LogH1 = N3.frac (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267) (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465) := rfl
  have hInt19 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20186462459699236749409 : Int) * (371199800396947556709870951995334966158858714134577466291816099444826635027675322527620227893585799267 : Int) * (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) = (7493210835760831693526414764628075288872927167431698083107839140474392368144476390062818032260953221571551942993500254883203 : Int) * 4231019377732867314991201 * 1110409826600963536667766977814523547212144364041426415485748633496701927223848570882052751857835635465 := rfl
  have hBridge23 : ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH1) = N3.frac (7493210835760831693526414764628075288872927167431698083107839140474392368144476390062818032260953221571551942993500254883203) (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 + (7493210835760831693526414764628075288872927167431698083107839140474392368144476390062818032260953221571551942993500254883203 : Int) * 1) * (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) = (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668 : Int) * 1 * 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH1)) = N3.frac (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668) (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668 : Int) * 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 = (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668 : Int) * 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082E2LogY ^ 2) * q11EdgeS004G007082E2LogH1)) = q11EdgeS004G007082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 0 5 q11EdgeS004G007082E2LogH1 q11EdgeS004G007082E2LogH0 q11EdgeS004G007082E2LogH1_exact hBridge32
theorem q11EdgeS004G007082E2LogP0_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082E2LogP0 := by
  have hBridge1 : q11EdgeS004G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082E2LogP1_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082E2LogP1 := by
  have hBridge1 : q11EdgeS004G007082E2LogP1 = N3.frac (20186462459699236749409) (4231019377732867314991201) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20186462459699236749409 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 1 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP0 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20186462459699236749409 : Int) * 4231019377732867314991201 = (20186462459699236749409 : Int) * 4231019377732867314991201 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP0 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 0 q11EdgeS004G007082E2LogP0 q11EdgeS004G007082E2LogP1 q11EdgeS004G007082E2LogP0_exact hBridge19
theorem q11EdgeS004G007082E2LogP2_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082E2LogP2 := by
  have hBridge1 : q11EdgeS004G007082E2LogP2 = N3.frac (407493266636846559465284869905186064661849281) (17901524974751019750532562532385966225990707422401) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP1 = N3.frac (20186462459699236749409) (4231019377732867314991201) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17901524974751019750532562532385966225990707422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20186462459699236749409 : Int) * (20186462459699236749409 : Int) * (17901524974751019750532562532385966225990707422401 : Int) = (407493266636846559465284869905186064661849281 : Int) * 4231019377732867314991201 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP1 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (407493266636846559465284869905186064661849281) (17901524974751019750532562532385966225990707422401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17901524974751019750532562532385966225990707422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17901524974751019750532562532385966225990707422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407493266636846559465284869905186064661849281 : Int) * 17901524974751019750532562532385966225990707422401 = (407493266636846559465284869905186064661849281 : Int) * 17901524974751019750532562532385966225990707422401 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP1 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 1 q11EdgeS004G007082E2LogP1 q11EdgeS004G007082E2LogP2 q11EdgeS004G007082E2LogP1_exact hBridge19
theorem q11EdgeS004G007082E2LogP3_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082E2LogP3 := by
  have hBridge1 : q11EdgeS004G007082E2LogP3 = N3.frac (8225847529544914525958487637988548597319058794308118355021123824929) (75741699059140442857506685263821147845428611720116383710960099488705293601) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP2 = N3.frac (407493266636846559465284869905186064661849281) (17901524974751019750532562532385966225990707422401) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (17901524974751019750532562532385966225990707422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75741699059140442857506685263821147845428611720116383710960099488705293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407493266636846559465284869905186064661849281 : Int) * (20186462459699236749409 : Int) * (75741699059140442857506685263821147845428611720116383710960099488705293601 : Int) = (8225847529544914525958487637988548597319058794308118355021123824929 : Int) * 17901524974751019750532562532385966225990707422401 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP2 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (8225847529544914525958487637988548597319058794308118355021123824929) (75741699059140442857506685263821147845428611720116383710960099488705293601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75741699059140442857506685263821147845428611720116383710960099488705293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75741699059140442857506685263821147845428611720116383710960099488705293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8225847529544914525958487637988548597319058794308118355021123824929 : Int) * 75741699059140442857506685263821147845428611720116383710960099488705293601 = (8225847529544914525958487637988548597319058794308118355021123824929 : Int) * 75741699059140442857506685263821147845428611720116383710960099488705293601 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP2 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 2 q11EdgeS004G007082E2LogP2 q11EdgeS004G007082E2LogP3 q11EdgeS004G007082E2LogP2_exact hBridge19
theorem q11EdgeS004G007082E2LogP4_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082E2LogP4 := by
  have hBridge1 : q11EdgeS004G007082E2LogP4 = N3.frac (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961) (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP3 = N3.frac (8225847529544914525958487637988548597319058794308118355021123824929) (75741699059140442857506685263821147845428611720116383710960099488705293601) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (75741699059140442857506685263821147845428611720116383710960099488705293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8225847529544914525958487637988548597319058794308118355021123824929 : Int) * (20186462459699236749409 : Int) * (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 : Int) = (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961 : Int) * 75741699059140442857506685263821147845428611720116383710960099488705293601 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP3 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961) (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961 : Int) * 320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 = (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961 : Int) * 320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP3 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 3 q11EdgeS004G007082E2LogP3 q11EdgeS004G007082E2LogP4 q11EdgeS004G007082E2LogP3_exact hBridge19
theorem q11EdgeS004G007082E2LogP5_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082E2LogP5 := by
  have hBridge1 : q11EdgeS004G007082E2LogP5 = N3.frac (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049) (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP4 = N3.frac (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961) (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166050762354368125320317830818869377577739111460869839215938113673663965697284438760216961 : Int) * (20186462459699236749409 : Int) * (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 : Int) = (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049 : Int) * 320464596421634498316815866613138108863533726996082659591846647473795649992452690009250433436604801 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP4 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049) (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049 : Int) * 1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 = (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049 : Int) * 1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP4 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 4 q11EdgeS004G007082E2LogP4 q11EdgeS004G007082E2LogP5 q11EdgeS004G007082E2LogP4_exact hBridge19
theorem q11EdgeS004G007082E2LogP6_exact : (q11EdgeS004G007082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082E2LogP6 := by
  have hBridge1 : q11EdgeS004G007082E2LogP6 = N3.frac (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041) (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201) := rfl
  have hBridge2 : q11EdgeS004G007082E2LogP5 = N3.frac (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049) (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001) := rfl
  have hBridge3 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hInt4 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge8 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge10 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge9.trans hBridge8
  have hInt11 : (1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3351977480670891411750357957474560106222255151838895023315243289813693260358980008063149436978740132797228526049 : Int) * (20186462459699236749409 : Int) * (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 : Int) = (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041 : Int) * 1355891917337278452719383931290137602942225654370120397522469957663414611960500727402439538383246713218108365661170629356001 * 4231019377732867314991201 := rfl
  have hBridge15 : (q11EdgeS004G007082E2LogP5 * (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041) (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041 : Int) * 5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 = (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041 : Int) * 5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 := rfl
  have hBridge19 : (q11EdgeS004G007082E2LogP5 * (q11EdgeS004G007082E2LogY ^ 2)) = q11EdgeS004G007082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2LogY ^ 2) 5 q11EdgeS004G007082E2LogP5 q11EdgeS004G007082E2LogP6 q11EdgeS004G007082E2LogP5_exact hBridge19
def q11EdgeS004G007082E2LogPositive : QI := ⟨((-28570578901 : Rat) / 34359738368), ((-914258524829 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082E2LogPositive_exact : logPos q11EdgeS004G007082E2LogArgument q11EdgeS004G007082E2LogK = q11EdgeS004G007082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082E2LogArgument q11EdgeS004G007082E2LogK q11EdgeS004G007082E2LogDown q11EdgeS004G007082E2LogUp q11EdgeS004G007082E2LogY q11EdgeS004G007082E2LogH0 q11EdgeS004G007082E2LogP6 q11EdgeS004G007082E2LogPositive
    q11EdgeS004G007082E2LogDown_exact q11EdgeS004G007082E2LogUp_exact q11EdgeS004G007082E2LogY_exact q11EdgeS004G007082E2LogH0_exact q11EdgeS004G007082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2LogDown = N3.frac (957432556623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082E2LogUp = N3.frac (59839534789) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G007082E2LogY = N3.frac (-142079071153) (2056944184399) := rfl
  have hBridge7 : q11EdgeS004G007082E2LogH0 = N3.frac (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668) (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465) := rfl
  have hBridge8 : q11EdgeS004G007082E2LogP6 = N3.frac (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041) (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (957432556623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957432556622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2056944184399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056944184398 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142079071153 : Int) * 1 < (0 : Int) * 2056944184399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142079071152 rfl
  have hBridge16 : q11EdgeS004G007082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082E2LogY) = N3.frac (142079071153) (2056944184399) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142079071153) (2056944184399))
  have hInt18 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142079071153 : Int) * (4705658704409430670366191736684954869483684819559898875498466242444206022811279496839515818530210814522317038958949730973426668 : Int) * (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) = (-668575617885521295059178644322102343245966283850876838477431273602598896147594920722431606603022858196606368284672891873123695514999708204 : Int) * 2056944184399 * 4698165493573669838672665321920326794194811892392467177415358403303731630443135020449453000497949861300745487015956230718543465 := rfl
  have hBridge22 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0) = N3.frac (-668575617885521295059178644322102343245966283850876838477431273602598896147594920722431606603022858196606368284672891873123695514999708204) (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-668575617885521295059178644322102343245966283850876838477431273602598896147594920722431606603022858196606368284672891873123695514999708204 : Int) * (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) = (-1337151235771042590118357288644204686491932567701753676954862547205197792295189841444863213206045716393212736569345783746247391029999416408 : Int) * 1 * 9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) = N3.frac (-1337151235771042590118357288644204686491932567701753676954862547205197792295189841444863213206045716393212736569345783746247391029999416408) (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11800287633166044454234271378277577412484996412461454885268229495406453881927715167505598650330147430922975267321109940893360644783091528396227475698543436317199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142079071153 : Int) * (67664567579320173455040595627650861316971293996402238651460321077233114089027188992888707708159217294139951052629309159569631041855041 : Int) * (11800287633166044454234271378277577412484996412461454885268229495406453881927715167505598650330147430922975267321109940893360644783091528396227475698543436317199 : Int) = (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 2056944184399 * 5736804976365396246777534472862167444118158726983867226414572692200499387852964663504095232946784438841733916598710248800059445614916991639611547201 := rfl
  have hBridge32 : ((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) = N3.frac (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273) (11800287633166044454234271378277577412484996412461454885268229495406453881927715167505598650330147430922975267321109940893360644783091528396227475698543436317199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2056944184399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142079071153 : Int) * (-142079071153 : Int) * (4231019377732867314991201 : Int) = (20186462459699236749409 : Int) * 2056944184399 * 2056944184399 := rfl
  have hBridge37 : (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) = N3.frac (20186462459699236749409) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082E2LogY ^ 2) = (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogY) := pow_two q11EdgeS004G007082E2LogY
  have hBridge39 : (q11EdgeS004G007082E2LogY ^ 2) = N3.frac (20186462459699236749409) (4231019377732867314991201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4231019377732867314991201 - (20186462459699236749409 : Int) * 1) * (4231019377732867314991201 : Int) = (4210832915273168078241792 : Int) * 1 * 4231019377732867314991201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2)) = N3.frac (4210832915273168078241792) (4231019377732867314991201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11800287633166044454234271378277577412484996412461454885268229495406453881927715167505598650330147430922975267321109940893360644783091528396227475698543436317199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4231019377732867314991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11743987710605018768491088341332075425228943828744182014374308897826865014002063953739560479179196920358970545826856825217244785187673136988344704310923659051008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4210832915273168078241792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 4231019377732867314991201 * (11743987710605018768491088341332075425228943828744182014374308897826865014002063953739560479179196920358970545826856825217244785187673136988344704310923659051008 : Int) = (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 11800287633166044454234271378277577412484996412461454885268229495406453881927715167505598650330147430922975267321109940893360644783091528396227475698543436317199 * (4210832915273168078241792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))) = N3.frac (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273) (11743987710605018768491088341332075425228943828744182014374308897826865014002063953739560479179196920358970545826856825217244785187673136988344704310923659051008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11743987710605018768491088341332075425228943828744182014374308897826865014002063953739560479179196920358970545826856825217244785187673136988344704310923659051008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * (5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 : Int) = (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 1 * 11743987710605018768491088341332075425228943828744182014374308897826865014002063953739560479179196920358970545826856825217244785187673136988344704310923659051008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2)))) = N3.frac (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273) (5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G007082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G007082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G007082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G007082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((59839534789 : Int) * 1099511627776 - (957432556623 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (957432556623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (957432556623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (957432556623 : Int) = (1 : Int) * 1099511627776 * (957432556623 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) / q11EdgeS004G007082E2LogDown) = N3.frac (1) (957432556623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1337151235771042590118357288644204686491932567701753676954862547205197792295189841444863213206045716393212736569345783746247391029999416408 : Int) * 5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 - (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535) * (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) = (-938420072713827533133917216743702551982502751209813221154023675453497572014376013148191664184502258514534627847507875795309842382000805550341716569144617215129171 : Int) * 9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 * 5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) = N3.frac (-938420072713827533133917216743702551982502751209813221154023675453497572014376013148191664184502258514534627847507875795309842382000805550341716569144617215129171) (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-938420072713827533133917216743702551982502751209813221154023675453497572014376013148191664184502258514534627847507875795309842382000805550341716569144617215129171 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) * (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Int) = (-537819884821669134291888375080583353970893543405473279838915664734134970601715150806601386050441747655982107428710211075223533069493473948652136949787033120007603574178890680291 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogK : Rat) * L2.hi)) = N3.frac (-537819884821669134291888375080583353970893543405473279838915664734134970601715150806601386050441747655982107428710211075223533069493473948652136949787033120007603574178890680291) (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1337151235771042590118357288644204686491932567701753676954862547205197792295189841444863213206045716393212736569345783746247391029999416408 : Int) * 5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 + (9613718911639207895687014632684507419295699766173315391369317725688429225022660761472213113477772992586898235546456863815728239653679891350732273 : Int) * 9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535) * (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) = (-938420072713805325443231330173463514978701249997674648087563815094943508890429672876681861838143257702242494191895000060385730066645391218108116568595597023578541 : Int) * 9663864189350417582129851479332897374144593675914449151060012023739865165655032843587034288514938818324857099040716133294436657339656402535 * 5871993855302509384245544170666037712614471914372091007187154448913432507001031976869780239589598460179485272913428412608622392593836568494172352155461829525504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) = N3.frac (-938420072713805325443231330173463514978701249997674648087563815094943508890429672876681861838143257702242494191895000060385730066645391218108116568595597023578541) (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (957432556623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-938420072713805325443231330173463514978701249997674648087563815094943508890429672876681861838143257702242494191895000060385730066645391218108116568595597023578541 : Int) * 957432556623 + (1 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) * (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) = (-938420072706721638079605415293601566199339626254719929228767274167343258799706772141033778470717176320046903257342057682699832037432517459043816602683731595037101 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 * 957432556623 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) / q11EdgeS004G007082E2LogDown)) = N3.frac (-938420072706721638079605415293601566199339626254719929228767274167343258799706772141033778470717176320046903257342057682699832037432517459043816602683731595037101) (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-938420072706721638079605415293601566199339626254719929228767274167343258799706772141033778470717176320046903257342057682699832037432517459043816602683731595037101 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120) * (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Int) = (-537819884820991463330404042580795509873568530390468877155340404920134451962344193966500821069041136338559972956159646849634036854170664928813721915501796107458886164402245171229 : Int) * 6782152902874398338803603517119273558069715061099765113301163388495014545586191933284596176725986221507305490215009816562958863445881236610769066739558413101957120 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) / q11EdgeS004G007082E2LogDown)) + ((q11EdgeS004G007082E2LogK : Rat) * L2.lo)) = N3.frac (-537819884820991463330404042580795509873568530390468877155340404920134451962344193966500821069041136338559972956159646849634036854170664928813721915501796107458886164402245171229) (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-914258524832 : Int) * 646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 ≤ (-537819884821669134291888375080583353970893543405473279838915664734134970601715150806601386050441747655982107428710211075223533069493473948652136949787033120007603574178890680291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592688509495979039320704207358777196371579694376154420852149195992086248670466692068864728469988800553292277623051682203110403709425744815669805370248868241652345495286588637184 rfl
  have hInt115 : (-537819884821669134291888375080583353970893543405473279838915664734134970601715150806601386050441747655982107428710211075223533069493473948652136949787033120007603574178890680291 : Int) * 1099511627776 < ((-914258524832 : Int)+1) * 646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54107993845161549325574509407510946602292973041349423723843711388496040604339514947564808037234922048341317864067021311270896591733278146020054662744297070347654504713411362815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogK : Rat) * L2.hi))) = N3.frac (-914258524832) 1099511627776 := root129_rdn_cert (-914258524832 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-914258524829 : Int)-1) * 646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 < (-537819884820991463330404042580795509873568530390468877155340404920134451962344193966500821069041136338559972956159646849634036854170664928813721915501796107458886164402245171229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44202604771863289990698411933739337871710665965563309193992624913911146078467832273054969435840257396459148793954132051720941810418489735121881657666155342202265752966367543295 rfl
  have hInt119 : (-537819884820991463330404042580795509873568530390468877155340404920134451962344193966500821069041136338559972956159646849634036854170664928813721915501796107458886164402245171229 : Int) * 1099511627776 ≤ (-914258524829 : Int) * 646796503341140588646278716766288142973872667417503844575992907380582289274806207016429536507223722601633595487118703514381300301159022961689860032993165312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602593898569277298655580304832548805102162001451940535382000282466671143196338374743374567071383465205174446693164571462660358490740533226567978375327009969797734247033632456704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) / q11EdgeS004G007082E2LogDown)) + ((q11EdgeS004G007082E2LogK : Rat) * L2.lo))) = N3.frac (-914258524829) 1099511627776 := root129_rup_cert (-914258524829 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082E2LogPositive.lo = N3.frac (-28570578901) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G007082E2LogPositive.hi = N3.frac (-914258524829) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-914258524832 : Int) * 34359738368 = (-28570578901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogK : Rat) * L2.hi))) = q11EdgeS004G007082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-914258524829 : Int) * 1099511627776 = (-914258524829 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082E2LogY * q11EdgeS004G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082E2LogY) * q11EdgeS004G007082E2LogP6) / ((1 : Rat) - (q11EdgeS004G007082E2LogY ^ 2))))) + ((q11EdgeS004G007082E2LogUp - q11EdgeS004G007082E2LogDown) / q11EdgeS004G007082E2LogDown)) + ((q11EdgeS004G007082E2LogK : Rat) * L2.lo))) = q11EdgeS004G007082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082E2LogValue : QI := ⟨((-28570578901 : Rat) / 34359738368), ((-914258524829 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082E2LogValue_exact : logI q11EdgeS004G007082E2LogArgument = q11EdgeS004G007082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082E2LogArgument q11EdgeS004G007082E2LogK q11EdgeS004G007082E2LogPositive q11EdgeS004G007082E2LogValue q11EdgeS004G007082E2LogK_exact q11EdgeS004G007082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2LogArgument = N3.frac (20691459451853431003468109365846983633281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (20691459451853431003468109365846983633281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20691459451853431003468109365846983633280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082E2LogPositive.lo = N3.frac (-28570578901) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G007082E2LogPositive.hi = N3.frac (-914258524829) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082E2LogValue.lo = N3.frac (-28570578901) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G007082E2LogValue.hi = N3.frac (-914258524829) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-28570578901 : Int) * 34359738368 = (-28570578901 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G007082E2LogPositive.lo = q11EdgeS004G007082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-914258524829 : Int) * 1099511627776 = (-914258524829 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082E2LogPositive.hi = q11EdgeS004G007082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082E2AtanMagnitude : Rat := ((42576525141538843841 : Rat) / 137399777870000000000)
def q11EdgeS004G007082E2AtanReduced : Rat := ((42576525141538843841 : Rat) / 137399777870000000000)
def q11EdgeS004G007082E2AtanRatio : Rat := ((32906322696155375364 : Rat) / 592175636621538843841)
def q11EdgeS004G007082E2AtanDown : Rat := ((61098232001 : Rat) / 1099511627776)
def q11EdgeS004G007082E2AtanUp : Rat := ((30549116001 : Rat) / 549755813888)
def q11EdgeS004G007082E2AtanIndex : Nat := 1
theorem q11EdgeS004G007082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082E2AtanArgument = q11EdgeS004G007082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082E2AtanArgument = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (42576525141538843841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42576525141538843841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082E2AtanMagnitude = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42576525141538843841 : Int) * 137399777870000000000 = (42576525141538843841 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082E2AtanArgument = q11EdgeS004G007082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082E2AtanMagnitude = q11EdgeS004G007082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G007082E2AtanMagnitude = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (42576525141538843841 : Int) * 1 ≤ (1 : Int) * 137399777870000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94823252728461156159 rfl
  have hBridge6 : q11EdgeS004G007082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082E2AtanReduced = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42576525141538843841 : Int) * 137399777870000000000 = (42576525141538843841 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082E2AtanMagnitude = q11EdgeS004G007082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082E2AtanIndex_exact : atIdx q11EdgeS004G007082E2AtanReduced = q11EdgeS004G007082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G007082E2AtanReduced = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt12 : (1 : Int) * 137399777870000000000 ≤ (42576525141538843841 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203212423262310750728 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (42576525141538843841 : Int) * 8 < (3 : Int) * 137399777870000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71587132477689249271 rfl
  have hBridge25 : q11EdgeS004G007082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082E2AtanIndex]
theorem q11EdgeS004G007082E2AtanRatio_exact : (q11EdgeS004G007082E2AtanReduced - (q11EdgeS004G007082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082E2AtanReduced * ((q11EdgeS004G007082E2AtanIndex : Rat) / 4)) = q11EdgeS004G007082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G007082E2AtanReduced = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42576525141538843841 : Int) * 4 - (1 : Int) * 137399777870000000000) * (137399777870000000000 : Int) = (8226580674038843841 : Int) * 137399777870000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082E2AtanReduced - ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (8226580674038843841) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549599111480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42576525141538843841 : Int) * (1 : Int) * (549599111480000000000 : Int) = (42576525141538843841 : Int) * 137399777870000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082E2AtanReduced * ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (42576525141538843841) (549599111480000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549599111480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549599111480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 549599111480000000000 + (42576525141538843841 : Int) * 1) * (549599111480000000000 : Int) = (592175636621538843841 : Int) * 1 * 549599111480000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082E2AtanReduced * ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (592175636621538843841) (549599111480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (549599111480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (592175636621538843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592175636621538843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8226580674038843841 : Int) * 549599111480000000000 * (592175636621538843841 : Int) = (32906322696155375364 : Int) * 137399777870000000000 * (592175636621538843841 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082E2AtanReduced - ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082E2AtanReduced * ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32906322696155375364) (592175636621538843841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082E2AtanRatio = N3.frac (32906322696155375364) (592175636621538843841) := rfl
  have hInt35 : (592175636621538843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (592175636621538843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32906322696155375364 : Int) * 592175636621538843841 = (32906322696155375364 : Int) * 592175636621538843841 := rfl
  have hBridge38 : ((q11EdgeS004G007082E2AtanReduced - ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082E2AtanReduced * ((q11EdgeS004G007082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082E2AtanDown_exact : rdn q11EdgeS004G007082E2AtanRatio = q11EdgeS004G007082E2AtanDown := by
  have hBridge1 : q11EdgeS004G007082E2AtanRatio = N3.frac (32906322696155375364) (592175636621538843841) := rfl
  have hInt2 : 0 < (592175636621538843841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61098232001 : Int) * 592175636621538843841 ≤ (32906322696155375364 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129477708853200554623 rfl
  have hInt4 : (32906322696155375364 : Int) * 1099511627776 < ((61098232001 : Int)+1) * 592175636621538843841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462697927768338289217 rfl
  have hBridge5 : (rdn q11EdgeS004G007082E2AtanRatio) = N3.frac (61098232001) 1099511627776 := root129_rdn_cert (61098232001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61098232001 : Int) * 1099511627776 = (61098232001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082E2AtanRatio) = q11EdgeS004G007082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082E2AtanUp_exact : rup q11EdgeS004G007082E2AtanRatio = q11EdgeS004G007082E2AtanUp := by
  have hBridge1 : q11EdgeS004G007082E2AtanRatio = N3.frac (32906322696155375364) (592175636621538843841) := rfl
  have hInt2 : 0 < (592175636621538843841 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61098232002 : Int)-1) * 592175636621538843841 < (32906322696155375364 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129477708853200554622 rfl
  have hInt4 : (32906322696155375364 : Int) * 1099511627776 ≤ (61098232002 : Int) * 592175636621538843841 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462697927768338289218 rfl
  have hBridge5 : (rup q11EdgeS004G007082E2AtanRatio) = N3.frac (61098232002) 1099511627776 := root129_rup_cert (61098232002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082E2AtanUp = N3.frac (30549116001) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61098232002 : Int) * 549755813888 = (30549116001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082E2AtanRatio) = q11EdgeS004G007082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082E2AtanH0 : Rat := ((8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G007082E2AtanH1 : Rat := ((2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G007082E2AtanH2 : Rat := ((1221730875971538322308838366713777773965491304558172536495764863864173729093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G007082E2AtanH3 : Rat := ((144342045732445101291855112676509633218875799715135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G007082E2AtanH4 : Rat := ((13264587070178088737591927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G007082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082E2AtanP1 : Rat := ((3732993953648020464001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082E2AtanP2 : Rat := ((13935243857972679156491904893670071336928001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082E2AtanP3 : Rat := ((52020181064422725321203962551692469778427295524940806613949392001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082E2AtanP4 : Rat := ((194191021381165278930617623420962003175211926258422117478931178157790264636619857856001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082E2AtanP5 : Rat := ((724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082E2AtanP6 : Rat := ((2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082E2AtanH6_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 6 0 = q11EdgeS004G007082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082E2AtanH5_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 5 1 = q11EdgeS004G007082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3732993953648020464001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH6)) = q11EdgeS004G007082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 5 0 q11EdgeS004G007082E2AtanH6 q11EdgeS004G007082E2AtanH5 q11EdgeS004G007082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ca5f0532b818ebe : q11EdgeS004G007082E2AtanH4 = N3.frac (13264587070178088737591927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanH4_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 4 2 = q11EdgeS004G007082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH4 = N3.frac (13264587070178088737591927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ca5f0532b818ebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3732993953648020464001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3732993953648020464001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH5) = N3.frac (-3732993953648020464001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3732993953648020464001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264587070178088737591927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH5)) = N3.frac (13264587070178088737591927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264587070178088737591927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264587070178088737591927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH5)) = q11EdgeS004G007082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 4 1 q11EdgeS004G007082E2AtanH5 q11EdgeS004G007082E2AtanH4 q11EdgeS004G007082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dc75df1d6be8aad : q11EdgeS004G007082E2AtanH3 = N3.frac (144342045732445101291855112676509633218875799715135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanH3_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 3 3 = q11EdgeS004G007082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH3 = N3.frac (144342045732445101291855112676509633218875799715135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dc75df1d6be8aad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH4 = N3.frac (13264587070178088737591927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ca5f0532b818ebe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3732993953648020464001 : Int) * (13264587070178088737591927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49516623330612515758526537486055103865931719927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH4) = N3.frac (-49516623330612515758526537486055103865931719927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49516623330612515758526537486055103865931719927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144342045732445101291855112676509633218875799715135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH4)) = N3.frac (144342045732445101291855112676509633218875799715135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144342045732445101291855112676509633218875799715135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144342045732445101291855112676509633218875799715135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH4)) = q11EdgeS004G007082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 3 2 q11EdgeS004G007082E2AtanH4 q11EdgeS004G007082E2AtanH3 q11EdgeS004G007082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99b4ed584e6d50a2 : q11EdgeS004G007082E2AtanH2 = N3.frac (1221730875971538322308838366713777773965491304558172536495764863864173729093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanH2_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 2 4 = q11EdgeS004G007082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH2 = N3.frac (1221730875971538322308838366713777773965491304558172536495764863864173729093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b4ed584e6d50a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH3 = N3.frac (144342045732445101291855112676509633218875799715135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dc75df1d6be8aad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3732993953648020464001 : Int) * (144342045732445101291855112676509633218875799715135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-538827983976403618477360260212951500591007195326280296501646726322355135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH3) = N3.frac (-538827983976403618477360260212951500591007195326280296501646726322355135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-538827983976403618477360260212951500591007195326280296501646726322355135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221730875971538322308838366713777773965491304558172536495764863864173729093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH3)) = N3.frac (1221730875971538322308838366713777773965491304558172536495764863864173729093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221730875971538322308838366713777773965491304558172536495764863864173729093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221730875971538322308838366713777773965491304558172536495764863864173729093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH3)) = q11EdgeS004G007082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 2 3 q11EdgeS004G007082E2AtanH3 q11EdgeS004G007082E2AtanH2 q11EdgeS004G007082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6daad2a59820f26a : q11EdgeS004G007082E2AtanH1 = N3.frac (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanH1_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 1 5 = q11EdgeS004G007082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH1 = N3.frac (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6daad2a59820f26a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH2 = N3.frac (1221730875971538322308838366713777773965491304558172536495764863864173729093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b4ed584e6d50a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3732993953648020464001 : Int) * (1221730875971538322308838366713777773965491304558172536495764863864173729093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4560713972986852166418083066689255440020153137234457988411079820311429397698283632396320332881093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH2) = N3.frac (-4560713972986852166418083066689255440020153137234457988411079820311429397698283632396320332881093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4560713972986852166418083066689255440020153137234457988411079820311429397698283632396320332881093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH2)) = N3.frac (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH2)) = q11EdgeS004G007082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 1 4 q11EdgeS004G007082E2AtanH2 q11EdgeS004G007082E2AtanH1 q11EdgeS004G007082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5e0fc5f2e0214d50 : q11EdgeS004G007082E2AtanH0 = N3.frac (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanH0_exact : hsum (-q11EdgeS004G007082E2AtanDown ^ 2) 0 6 = q11EdgeS004G007082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge8 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (-3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E2AtanH0 = N3.frac (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e0fc5f2e0214d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E2AtanH1 = N3.frac (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6daad2a59820f26a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3732993953648020464001 : Int) * (2462504312515664292999831987559143436926103570184699491300421977214352353878941551644124890078864187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9192513709453150210747257326304752420697899724778161806846722980912729234402947368125293679120374418873759902942801632187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH1) = N3.frac (-9192513709453150210747257326304752420697899724778161806846722980912729234402947368125293679120374418873759902942801632187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9192513709453150210747257326304752420697899724778161806846722980912729234402947368125293679120374418873759902942801632187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH1)) = N3.frac (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082E2AtanDown ^ 2)) * q11EdgeS004G007082E2AtanH1)) = q11EdgeS004G007082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E2AtanDown ^ 2) 0 5 q11EdgeS004G007082E2AtanH1 q11EdgeS004G007082E2AtanH0 q11EdgeS004G007082E2AtanH1_exact hBridge33
theorem q11EdgeS004G007082E2AtanP0_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b31943b47d24e597 : q11EdgeS004G007082E2AtanP1 = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP1_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP1 = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b31943b47d24e597
  have hBridge2 : q11EdgeS004G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP0 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3732993953648020464001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3732993953648020464001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP0 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 0 q11EdgeS004G007082E2AtanP0 q11EdgeS004G007082E2AtanP1 q11EdgeS004G007082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73a271722e14b632 : q11EdgeS004G007082E2AtanP2 = N3.frac (13935243857972679156491904893670071336928001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP2_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP2 = N3.frac (13935243857972679156491904893670071336928001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73a271722e14b632
  have hBridge2 : q11EdgeS004G007082E2AtanP1 = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b31943b47d24e597
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3732993953648020464001 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13935243857972679156491904893670071336928001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP1 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (13935243857972679156491904893670071336928001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13935243857972679156491904893670071336928001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13935243857972679156491904893670071336928001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP1 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 1 q11EdgeS004G007082E2AtanP1 q11EdgeS004G007082E2AtanP2 q11EdgeS004G007082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7440751da4119c2e : q11EdgeS004G007082E2AtanP3 = N3.frac (52020181064422725321203962551692469778427295524940806613949392001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP3_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP3 = N3.frac (52020181064422725321203962551692469778427295524940806613949392001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7440751da4119c2e
  have hBridge2 : q11EdgeS004G007082E2AtanP2 = N3.frac (13935243857972679156491904893670071336928001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73a271722e14b632
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13935243857972679156491904893670071336928001 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (52020181064422725321203962551692469778427295524940806613949392001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP2 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (52020181064422725321203962551692469778427295524940806613949392001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52020181064422725321203962551692469778427295524940806613949392001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (52020181064422725321203962551692469778427295524940806613949392001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP2 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 2 q11EdgeS004G007082E2AtanP2 q11EdgeS004G007082E2AtanP3 q11EdgeS004G007082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb9fd3f5c7d7eadc : q11EdgeS004G007082E2AtanP4 = N3.frac (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP4_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP4 = N3.frac (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb9fd3f5c7d7eadc
  have hBridge2 : q11EdgeS004G007082E2AtanP3 = N3.frac (52020181064422725321203962551692469778427295524940806613949392001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7440751da4119c2e
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52020181064422725321203962551692469778427295524940806613949392001 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP3 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP3 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 3 q11EdgeS004G007082E2AtanP3 q11EdgeS004G007082E2AtanP4 q11EdgeS004G007082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_78a1d41e9b3a3115 : q11EdgeS004G007082E2AtanP5 = N3.frac (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP5_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP5 = N3.frac (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78a1d41e9b3a3115
  have hBridge2 : q11EdgeS004G007082E2AtanP4 = N3.frac (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb9fd3f5c7d7eadc
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194191021381165278930617623420962003175211926258422117478931178157790264636619857856001 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP4 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP4 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 4 q11EdgeS004G007082E2AtanP4 q11EdgeS004G007082E2AtanP5 q11EdgeS004G007082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03da96907385e406 : q11EdgeS004G007082E2AtanP6 = N3.frac (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanP6_exact : (q11EdgeS004G007082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G007082E2AtanP6 = N3.frac (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_03da96907385e406
  have hBridge2 : q11EdgeS004G007082E2AtanP5 = N3.frac (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78a1d41e9b3a3115
  have hBridge3 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61098232001 : Int) * (61098232001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3732993953648020464001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E2AtanDown ^ 2) = (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanDown) := pow_two q11EdgeS004G007082E2AtanDown
  have hBridge10 : (q11EdgeS004G007082E2AtanDown ^ 2) = N3.frac (3732993953648020464001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724913908668623450121804730720371752710592602463562947625797389369014652142128515418834259706049433062320001 : Int) * (3732993953648020464001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E2AtanP5 * (q11EdgeS004G007082E2AtanDown ^ 2)) = N3.frac (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E2AtanP5 * (q11EdgeS004G007082E2AtanDown ^ 2)) = q11EdgeS004G007082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E2AtanDown ^ 2) 5 q11EdgeS004G007082E2AtanP5 q11EdgeS004G007082E2AtanP6 q11EdgeS004G007082E2AtanP5_exact hBridge19
def q11EdgeS004G007082E2AtanSeries : QI := ⟨((8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599 : Rat) / (45045 * 2 ^ 520)), ((8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G007082E2AtanShifted : QI := ⟨((4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G007082E2AtanPositive : QI := ⟨((4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G007082E2AtanValue : QI := ⟨((165196174661 : Rat) / 549755813888), ((82598087331 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2a9108b8b5835563 : q11EdgeS004G007082E2AtanSeries.lo = N3.frac (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efba2aa07cc3a8c8 : q11EdgeS004G007082E2AtanSeries.hi = N3.frac (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanSeries_exact : atser q11EdgeS004G007082E2AtanRatio = q11EdgeS004G007082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082E2AtanRatio q11EdgeS004G007082E2AtanDown q11EdgeS004G007082E2AtanUp q11EdgeS004G007082E2AtanH0 q11EdgeS004G007082E2AtanP6 q11EdgeS004G007082E2AtanSeries
    q11EdgeS004G007082E2AtanDown_exact q11EdgeS004G007082E2AtanUp_exact q11EdgeS004G007082E2AtanH0_exact q11EdgeS004G007082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2AtanDown = N3.frac (61098232001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082E2AtanUp = N3.frac (30549116001) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082E2AtanH0 = N3.frac (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e0fc5f2e0214d50
  have hBridge7 : q11EdgeS004G007082E2AtanP6 = N3.frac (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_03da96907385e406
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61098232001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61098232001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61098232001 : Int) * (8938303313861685112947012673664131392131732672428481310151387947432431281053951792023595855436557211506530730982627262915653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (546114529565628356255644469155418402548611708774147087167721937244381878681323982386927360841724829645335641328212679210128190688411653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) = N3.frac (546114529565628356255644469155418402548611708774147087167721937244381878681323982386927360841724829645335641328212679210128190688411653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61098232001 : Int) * (2706099237975324667594914077523822468349585706217745234038073558333858667591487584100685282953400350969948327363641550397562784001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) = N3.frac (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat)) = N3.frac (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((546114529565628356255644469155418402548611708774147087167721937244381878681323982386927360841724829645335641328212679210128190688411653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) - ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat))) = N3.frac (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((546114529565628356255644469155418402548611708774147087167721937244381878681323982386927360841724829645335641328212679210128190688411653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (165337879059545696054012266996211404775559467050725226532370260334185703886049448306094668360973185115396728284245668138393624761856549016001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8582755418361604239589133086080766044090323034759538759496450548623547843812786319171881333996412366405984382915483327378688082217850837892821891791219663539529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) + ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat))) = N3.frac (8582755418361604239589133086080766044090323034759538759496450548623547843812786319171881333996412366405984382915483327378688082217850837892821891791219663539529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30549116001 : Int) * 1099511627776 - (61098232001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G007082E2AtanUp - q11EdgeS004G007082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8582755418361604239589133086080766044090323034759538759496450548623547843812786319171881333996412366405984382915483327378688082217850837892821891791219663539529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) + ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G007082E2AtanUp - q11EdgeS004G007082E2AtanDown)) = N3.frac (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082E2AtanSeries.lo = N3.frac (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a9108b8b5835563
  have hBridge52 : q11EdgeS004G007082E2AtanSeries.hi = N3.frac (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efba2aa07cc3a8c8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) - ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat))) = q11EdgeS004G007082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanH0) + ((q11EdgeS004G007082E2AtanDown * q11EdgeS004G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G007082E2AtanUp - q11EdgeS004G007082E2AtanDown)) = q11EdgeS004G007082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d5825aee4099fc9 : q11EdgeS004G007082E2AtanShifted.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32263edb3c77754e : q11EdgeS004G007082E2AtanShifted.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanShifted_exact : atanS q11EdgeS004G007082E2AtanReduced = q11EdgeS004G007082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082E2AtanReduced q11EdgeS004G007082E2AtanRatio q11EdgeS004G007082E2AtanIndex q11EdgeS004G007082E2AtanSeries q11EdgeS004G007082E2AtanShifted
    q11EdgeS004G007082E2AtanIndex_exact q11EdgeS004G007082E2AtanRatio_exact q11EdgeS004G007082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082E2AtanSeries.lo = N3.frac (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a9108b8b5835563
  have hBridge9 : q11EdgeS004G007082E2AtanSeries.hi = N3.frac (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efba2aa07cc3a8c8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8582755418361603093797631203429092389785312751014503664869343887097727974486882203264953403673735605169932641371310477679361072395370638825002292125334982652599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082E2AtanSeries.lo) = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8582755418502223403038116956143350091306356211001984362832794174113998569059111189147017676354731554818479378756377731491051843546176291957295432602841504517449 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082E2AtanSeries.hi) = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082E2AtanShifted.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d5825aee4099fc9
  have hBridge21 : q11EdgeS004G007082E2AtanShifted.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32263edb3c77754e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082E2AtanSeries.lo) = q11EdgeS004G007082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082E2AtanSeries.hi) = q11EdgeS004G007082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b5f7089ef3fd1f3f : q11EdgeS004G007082E2AtanPositive.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cb49a5c66d048e1 : q11EdgeS004G007082E2AtanPositive.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E2AtanPositive_exact : atanP q11EdgeS004G007082E2AtanMagnitude = q11EdgeS004G007082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082E2AtanMagnitude q11EdgeS004G007082E2AtanReduced q11EdgeS004G007082E2AtanShifted q11EdgeS004G007082E2AtanPositive
    q11EdgeS004G007082E2AtanReduced_exact q11EdgeS004G007082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2AtanMagnitude = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hInt5 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (42576525141538843841 : Int) * 1 ≤ (1 : Int) * 137399777870000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94823252728461156159 rfl
  have hBridge8 : q11EdgeS004G007082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082E2AtanShifted.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d5825aee4099fc9
  have hBridge10 : q11EdgeS004G007082E2AtanShifted.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32263edb3c77754e
  have hBridge11 : q11EdgeS004G007082E2AtanPositive.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f7089ef3fd1f3f
  have hBridge12 : q11EdgeS004G007082E2AtanPositive.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cb49a5c66d048e1
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G007082E2AtanShifted.lo = q11EdgeS004G007082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G007082E2AtanShifted.hi = q11EdgeS004G007082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G007082E2AtanValue_exact : atanI q11EdgeS004G007082E2AtanArgument = q11EdgeS004G007082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082E2AtanArgument q11EdgeS004G007082E2AtanMagnitude q11EdgeS004G007082E2AtanPositive q11EdgeS004G007082E2AtanValue
    q11EdgeS004G007082E2AtanMagnitude_exact q11EdgeS004G007082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2AtanArgument = N3.frac (42576525141538843841) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (42576525141538843841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42576525141538843841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082E2AtanPositive.lo = N3.frac (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f7089ef3fd1f3f
  have hBridge10 : q11EdgeS004G007082E2AtanPositive.hi = N3.frac (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cb49a5c66d048e1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (330392349322 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5436416705847889445826438944849140087594779782015841357718207556457608800477264446442313603449064147645169422480058582732403932454914986255763755975441562116075137647062810624 rfl
  have hInt13 : (4430722787061303981162759453232250528074588461233138343793167042708999111381408072641677377982486734661832886728247575246679735400953730694306715509494111071803926630415003399 : Int) * 1099511627776 < ((330392349322 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9308571287420281607647974044510780293565084314385143986509278411131425885427592086029376527432971128240999646172535757128615199656025766752954596550902629883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G007082E2AtanPositive.lo) = N3.frac (330392349322) 1099511627776 := root129_rdn_cert (330392349322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((330392349324 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5436536883219448756194299288694299549012580173632821900353590644369297787527586404460971741397873274675390612763120435012015449560702055296391787263414900727606546583789764607 rfl
  have hInt17 : (4430722787074714578921025002254433089580135334467133977436827778803590803994857416551997380097463938652426552461457421194006689622434568362017525257853195972220052605487223033 : Int) * 1099511627776 ≤ (330392349324 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9308451110048722297280113700665620832147283922768163443873895323219736898377270128010718389484162001210778455889473904849003682550238697712326565262929291272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G007082E2AtanPositive.hi) = N3.frac (330392349324) 1099511627776 := root129_rup_cert (330392349324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082E2AtanValue.lo = N3.frac (165196174661) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G007082E2AtanValue.hi = N3.frac (82598087331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (330392349322 : Int) * 549755813888 = (165196174661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082E2AtanPositive.lo) = q11EdgeS004G007082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (330392349324 : Int) * 274877906944 = (82598087331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082E2AtanPositive.hi) = q11EdgeS004G007082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082E2 : EV := ⟨⟨((-95782248465 : Rat) / 1099511627776), ((-95782248463 : Rat) / 1099511627776)⟩, ⟨((-28570578901 : Rat) / 68719476736), ((-914258524829 : Rat) / 2199023255552)⟩, ⟨((165196174661 : Rat) / 549755813888), ((82598087331 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G007082E2AtU_exact : edge q11EdgeS004G007082E2U q11EdgeS004G007082Y = q11EdgeS004G007082E2 := by
  refine q11Edge082_exact q11EdgeS004G007082E2U q11EdgeS004G007082Y q11EdgeS004G007082E2LogArgument q11EdgeS004G007082E2AtanArgument q11EdgeS004G007082E2LogValue q11EdgeS004G007082E2AtanValue q11EdgeS004G007082E2
    q11EdgeS004G007082E2LogArgument_exact q11EdgeS004G007082E2AtanArgument_exact q11EdgeS004G007082E2LogValue_exact q11EdgeS004G007082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E2U = N3.frac (42576525141538843841) (217999941800047045000) := rfl
  have hBridge5 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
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
  have hInt17 : 0 < (217999941800047045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217999941800047044999 rfl
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (42576525141538843841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42576525141538843841 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082E2LogValue.lo = N3.frac (-28570578901) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G007082E2LogValue.hi = N3.frac (-914258524829) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-28570578901 : Int) * (68719476736 : Int) = (-28570578901 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) = N3.frac (-28570578901) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-914258524829 : Int) * (2199023255552 : Int) = (-914258524829 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) = N3.frac (-914258524829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082E2AtanValue.lo = N3.frac (165196174661) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G007082E2AtanValue.hi = N3.frac (82598087331) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-28570578901 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-97290055637 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) - (1 : Rat)) = N3.frac (-97290055637) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (42576525141538843841 : Int) * (-97290055637 : Int) * (14980841928977686872583045120000 : Int) = (-4142272499850443417087544781717 : Int) * 217999941800047045000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4142272499850443417087544781717) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (165196174661 : Int) * (187260524112221085907288064 : Int) = (35465496411554878987609375 : Int) * 43599988360009409 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.lo) = N3.frac (35465496411554878987609375) (187260524112221085907288064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4142272499850443417087544781717 : Int) * 187260524112221085907288064 + (35465496411554878987609375 : Int) * 14980841928977686872583045120000) * (14980841928977686872583045120000 : Int) = (-1305032786926053098078794781717 : Int) * 14980841928977686872583045120000 * 187260524112221085907288064 := rfl
  have hBridge57 : ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.lo)) = N3.frac (-1305032786926053098078794781717) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-914258524829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3113281780381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3113281780381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (42576525141538843841 : Int) * (-3113281780381 : Int) * (479386941727285979922657443840000 : Int) = (-132552719995086459771376816483421 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) - (1 : Rat))) = N3.frac (-132552719995086459771376816483421) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (93630262056110542953644032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (82598087331 : Int) * (93630262056110542953644032 : Int) = (17732748205884783070265625 : Int) * 43599988360009409 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.hi) = N3.frac (17732748205884783070265625) (93630262056110542953644032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (93630262056110542953644032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-132552719995086459771376816483421 : Int) * 93630262056110542953644032 + (17732748205884783070265625 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (-41761049180956370451616816483421 : Int) * 479386941727285979922657443840000 * 93630262056110542953644032 := rfl
  have hBridge77 : ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.hi)) = N3.frac (-41761049180956370451616816483421) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14980841928977686872583045120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-95782248465 : Int) * 14980841928977686872583045120000 ≤ (-1305032786926053098078794781717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2116274259094595276232466628608 rfl
  have hInt80 : (-1305032786926053098078794781717 : Int) * 1099511627776 < ((-95782248465 : Int)+1) * 14980841928977686872583045120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12864567669883091596350578491391 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.lo))) = N3.frac (-95782248465) 1099511627776 := root129_rdn_cert (-95782248465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-95782248463 : Int)-1) * 479386941727285979922657443840000 < (-41761049180956370451616816483421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333064601641616646340714434658303 rfl
  have hInt84 : (-41761049180956370451616816483421 : Int) * 1099511627776 ≤ (-95782248463 : Int) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146322340085669333581943009181696 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.hi))) = N3.frac (-95782248463) 1099511627776 := root129_rup_cert (-95782248463 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082E2.g.lo = N3.frac (-95782248465) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-95782248465 : Int) * 1099511627776 = (-95782248465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.lo))) = q11EdgeS004G007082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082E2.g.hi = N3.frac (-95782248463) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-95782248463 : Int) * 1099511627776 = (-95782248463 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E2AtanValue.hi))) = q11EdgeS004G007082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082E2.l.lo = N3.frac (-28570578901) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-28570578901 : Int) * 68719476736 = (-28570578901 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.lo) = q11EdgeS004G007082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082E2.l.hi = N3.frac (-914258524829) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-914258524829 : Int) * 2199023255552 = (-914258524829 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E2LogValue.hi) = q11EdgeS004G007082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082E2.a.lo = N3.frac (165196174661) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (165196174661 : Int) * 549755813888 = (165196174661 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G007082E2AtanValue.lo = q11EdgeS004G007082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082E2.a.hi = N3.frac (82598087331) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (82598087331 : Int) * 274877906944 = (82598087331 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G007082E2AtanValue.hi = q11EdgeS004G007082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082E2_exact : edge (q11EdgeS004G007082X - 2) q11EdgeS004G007082Y = q11EdgeS004G007082E2 := by
  rw [q11EdgeS004G007082E2U_exact]
  exact q11EdgeS004G007082E2AtU_exact

end Li2Lean.P0.Q11Data
end
