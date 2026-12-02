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
def q11EdgeS004G007082P01U : Rat := ((198413215283307645983 : Rat) / 108999970900023522500)
def q11EdgeS004G007082P01LogArgument : Rat := ((44087478738741522261625952962428856036289 : Rat) / 11880993656205974713630991053308006250000)
def q11EdgeS004G007082P01AtanArgument : Rat := ((198413215283307645983 : Rat) / 68699888935000000000)
theorem q11EdgeS004G007082P01U_exact : q11EdgeS004G007082X - pinnedEdge 1 = q11EdgeS004G007082P01U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (12 : Int) * 217999941800047045000) * (108999970900023522500 : Int) = (198413215283307645983 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 1) = N3.frac (198413215283307645983) (108999970900023522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P01U = N3.frac (198413215283307645983) (108999970900023522500) := rfl
  have hInt9 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (198413215283307645983 : Int) * 108999970900023522500 = (198413215283307645983 : Int) * 108999970900023522500 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 1) = q11EdgeS004G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P01LogArgument_exact : q11EdgeS004G007082P01U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P01LogArgument := by
  have hBridge1 : q11EdgeS004G007082P01U = N3.frac (198413215283307645983) (108999970900023522500) := rfl
  have hInt2 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (198413215283307645983 : Int) * (198413215283307645983 : Int) * (11880993656205974713630991053308006250000 : Int) = (39367803999060186827400952962428856036289 : Int) * 108999970900023522500 * 108999970900023522500 := rfl
  have hBridge6 : (q11EdgeS004G007082P01U * q11EdgeS004G007082P01U) = N3.frac (39367803999060186827400952962428856036289) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01U ^ 2) = (q11EdgeS004G007082P01U * q11EdgeS004G007082P01U) := pow_two q11EdgeS004G007082P01U
  have hBridge8 : (q11EdgeS004G007082P01U ^ 2) = N3.frac (39367803999060186827400952962428856036289) (11880993656205974713630991053308006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39367803999060186827400952962428856036289 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 11880993656205974713630991053308006250000) * (11880993656205974713630991053308006250000 : Int) = (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P01U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P01LogArgument = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := rfl
  have hInt23 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 = (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P01U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P01AtanArgument_exact : q11EdgeS004G007082P01U / q11EdgeS004G007082Y = q11EdgeS004G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P01U = N3.frac (198413215283307645983) (108999970900023522500) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (198413215283307645983 : Int) * 43599988360009409 * (68699888935000000000 : Int) = (198413215283307645983 : Int) * 108999970900023522500 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P01U / q11EdgeS004G007082Y) = N3.frac (198413215283307645983) (68699888935000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P01AtanArgument = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hInt10 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198413215283307645983 : Int) * 68699888935000000000 = (198413215283307645983 : Int) * 68699888935000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P01U / q11EdgeS004G007082Y) = q11EdgeS004G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P01LogK : Int := 2
def q11EdgeS004G007082P01LogDown : Rat := ((1020005079441 : Rat) / 1099511627776)
def q11EdgeS004G007082P01LogUp : Rat := ((510002539721 : Rat) / 549755813888)
def q11EdgeS004G007082P01LogY : Rat := ((-79506548335 : Rat) / 2119516707217)
theorem q11EdgeS004G007082P01LogK_exact : logRed q11EdgeS004G007082P01LogArgument = q11EdgeS004G007082P01LogK := by
  have hBridge1 : q11EdgeS004G007082P01LogArgument = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := rfl
  have hInt2 : (11880993656205974713630991053308006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2668755720405778056300443992149273850609 : Int) * 44087478738741522261625952962428856036289 + (-9903103602856158754130972689894929194251 : Int) * 11880993656205974713630991053308006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P01LogArgument.num = (44087478738741522261625952962428856036289 : Int) ∧ q11EdgeS004G007082P01LogArgument.den = (11880993656205974713630991053308006250000 : Nat) := N3.canonical hInt2 (2668755720405778056300443992149273850609) (-9903103602856158754130972689894929194251) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 44087478738741522261625952962428856036289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44087478738741522261625952962428856036289 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44087478738741522261625952962428856036289 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11880993656205974713630991053308006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11880993656205974713630991053308006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11880993656205974713630991053308006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44087478738741522261625952962428856036289 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P01LogArgument / pow2z (2 : Int)) = N3.frac (44087478738741522261625952962428856036289) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (44087478738741522261625952962428856036289 : Int) * 3 ≤ (4 : Int) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57833462283071028633217997965641531891133 rfl
  have hBridge42 : (q11EdgeS004G007082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt45 : (2 : Int) * 47523974624823898854523964213232025000000 ≤ (44087478738741522261625952962428856036289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37214486966576769075829930460822518108867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44087478738741522261625952962428856036289 : Int) - (Nat.log2 11880993656205974713630991053308006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G007082P01LogDown_exact : rdn (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK) = q11EdgeS004G007082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogArgument = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := rfl
  have hInt10 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44087478738741522261625952962428856036289 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK) = N3.frac (44087478738741522261625952962428856036289) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (47523974624823898854523964213232025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1020005079441 : Int) * 47523974624823898854523964213232025000000 ≤ (44087478738741522261625952962428856036289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27913453856427462611388147563383691363264 rfl
  have hInt18 : (44087478738741522261625952962428856036289 : Int) * 1099511627776 < ((1020005079441 : Int)+1) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19610520768396436243135816649848333636735 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK)) = N3.frac (1020005079441) 1099511627776 := root129_rdn_cert (1020005079441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P01LogDown = N3.frac (1020005079441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020005079441 : Int) * 1099511627776 = (1020005079441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK)) = q11EdgeS004G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P01LogUp_exact : rup (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK) = q11EdgeS004G007082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogArgument = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := rfl
  have hInt10 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44087478738741522261625952962428856036289 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (44087478738741522261625952962428856036289 : Int) * 11880993656205974713630991053308006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK) = N3.frac (44087478738741522261625952962428856036289) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (47523974624823898854523964213232025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1020005079442 : Int)-1) * 47523974624823898854523964213232025000000 < (44087478738741522261625952962428856036289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27913453856427462611388147563383691363263 rfl
  have hInt18 : (44087478738741522261625952962428856036289 : Int) * 1099511627776 ≤ (1020005079442 : Int) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19610520768396436243135816649848333636736 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK)) = N3.frac (1020005079442) 1099511627776 := root129_rup_cert (1020005079442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P01LogUp = N3.frac (510002539721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1020005079442 : Int) * 549755813888 = (510002539721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P01LogArgument / pow2z q11EdgeS004G007082P01LogK)) = q11EdgeS004G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P01LogY_exact : logCoordinate q11EdgeS004G007082P01LogDown = q11EdgeS004G007082P01LogY := by
  have hBridge1 : q11EdgeS004G007082P01LogDown = N3.frac (1020005079441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1020005079441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-79506548335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P01LogDown - (1 : Rat)) = N3.frac (-79506548335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1020005079441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2119516707217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P01LogDown + (1 : Rat)) = N3.frac (2119516707217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-79506548335 : Int) * 1099511627776 * (2119516707217 : Int) = (-79506548335 : Int) * 1099511627776 * (2119516707217 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P01LogDown - (1 : Rat)) / (q11EdgeS004G007082P01LogDown + (1 : Rat))) = N3.frac (-79506548335) (2119516707217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P01LogDown = ((q11EdgeS004G007082P01LogDown - (1 : Rat)) / (q11EdgeS004G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P01LogDown = N3.frac (-79506548335) (2119516707217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt23 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-79506548335 : Int) * 2119516707217 = (-79506548335 : Int) * 2119516707217 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P01LogDown = q11EdgeS004G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P01LogH0 : Rat := ((181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876 : Rat) / 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451)
def q11EdgeS004G007082P01LogH1 : Rat := ((13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873 : Rat) / 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859)
def q11EdgeS004G007082P01LogH2 : Rat := ((8984481586654873103491202952626097663310125584389479544812317124825654641056 : Rat) / 44877252924527820550803081933250028048861992386942234893245441738563265184655)
def q11EdgeS004G007082P01LogH3 : Rat := ((285732817026314340929510536005576348128383891689497 : Rat) / 1997940597408841629260226634970283699224337449254179)
def q11EdgeS004G007082P01LogH4 : Rat := ((49472753414945246320186004 : Rat) / 444742756145027415888623811)
def q11EdgeS004G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P01LogP1 : Rat := ((6321291228145691272225 : Rat) / 4492351072171994099885089)
def q11EdgeS004G007082P01LogP2 : Rat := ((39958722791031661906245331031402539056450625 : Rat) / 20181218155644864942022491262326097971963004537921)
def q11EdgeS004G007082P01LogP3 : Rat := ((252590723866853758638121875108138013625400039968847042649146390625 : Rat) / 90661117019248122324854710976262682926993924014024716956051397451642959969)
def q11EdgeS004G007082P01LogP4 : Rat := ((1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625 : Rat) / 407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241)
def q11EdgeS004G007082P01LogP5 : Rat := ((10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625 : Rat) / 1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449)
def q11EdgeS004G007082P01LogP6 : Rat := ((63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625 : Rat) / 8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961)
theorem q11EdgeS004G007082P01LogH6_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 6 0 = q11EdgeS004G007082P01LogH6 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P01LogH5_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 5 1 = q11EdgeS004G007082P01LogH5 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4492351072171994099885089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH6)) = q11EdgeS004G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 5 0 q11EdgeS004G007082P01LogH6 q11EdgeS004G007082P01LogH5 q11EdgeS004G007082P01LogH6_exact hBridge32
theorem q11EdgeS004G007082P01LogH4_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 4 2 = q11EdgeS004G007082P01LogH4 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH4 = N3.frac (49472753414945246320186004) (444742756145027415888623811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49415861793891935098735979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (1 : Int) * (49415861793891935098735979 : Int) = (6321291228145691272225 : Int) * 4492351072171994099885089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH5) = N3.frac (6321291228145691272225) (49415861793891935098735979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49415861793891935098735979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444742756145027415888623811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49415861793891935098735979 + (6321291228145691272225 : Int) * 9) * (444742756145027415888623811 : Int) = (49472753414945246320186004 : Int) * 9 * 49415861793891935098735979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH5)) = N3.frac (49472753414945246320186004) (444742756145027415888623811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444742756145027415888623811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444742756145027415888623811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49472753414945246320186004 : Int) * 444742756145027415888623811 = (49472753414945246320186004 : Int) * 444742756145027415888623811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH5)) = q11EdgeS004G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 4 1 q11EdgeS004G007082P01LogH5 q11EdgeS004G007082P01LogH4 q11EdgeS004G007082P01LogH5_exact hBridge32
theorem q11EdgeS004G007082P01LogH3_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 3 3 = q11EdgeS004G007082P01LogH3 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH3 = N3.frac (285732817026314340929510536005576348128383891689497) (1997940597408841629260226634970283699224337449254179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH4 = N3.frac (49472753414945246320186004) (444742756145027415888623811) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444742756145027415888623811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (49472753414945246320186004 : Int) * (1997940597408841629260226634970283699224337449254179 : Int) = (312731682194108178049588152678676810621398938900 : Int) * 4492351072171994099885089 * 444742756145027415888623811 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH4) = N3.frac (312731682194108178049588152678676810621398938900) (1997940597408841629260226634970283699224337449254179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1997940597408841629260226634970283699224337449254179 + (312731682194108178049588152678676810621398938900 : Int) * 7) * (1997940597408841629260226634970283699224337449254179 : Int) = (285732817026314340929510536005576348128383891689497 : Int) * 7 * 1997940597408841629260226634970283699224337449254179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH4)) = N3.frac (285732817026314340929510536005576348128383891689497) (1997940597408841629260226634970283699224337449254179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285732817026314340929510536005576348128383891689497 : Int) * 1997940597408841629260226634970283699224337449254179 = (285732817026314340929510536005576348128383891689497 : Int) * 1997940597408841629260226634970283699224337449254179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH4)) = q11EdgeS004G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 3 2 q11EdgeS004G007082P01LogH4 q11EdgeS004G007082P01LogH3 q11EdgeS004G007082P01LogH4_exact hBridge32
theorem q11EdgeS004G007082P01LogH2_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 2 4 = q11EdgeS004G007082P01LogH2 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH2 = N3.frac (8984481586654873103491202952626097663310125584389479544812317124825654641056) (44877252924527820550803081933250028048861992386942234893245441738563265184655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH3 = N3.frac (285732817026314340929510536005576348128383891689497) (1997940597408841629260226634970283699224337449254179) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1997940597408841629260226634970283699224337449254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8975450584905564110160616386650005609772398477388446978649088347712653036931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (285732817026314340929510536005576348128383891689497 : Int) * (8975450584905564110160616386650005609772398477388446978649088347712653036931 : Int) = (1806200349861798666117313195218410707545421400206513232645755422600320825 : Int) * 4492351072171994099885089 * 1997940597408841629260226634970283699224337449254179 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH3) = N3.frac (1806200349861798666117313195218410707545421400206513232645755422600320825) (8975450584905564110160616386650005609772398477388446978649088347712653036931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8975450584905564110160616386650005609772398477388446978649088347712653036931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44877252924527820550803081933250028048861992386942234893245441738563265184655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8975450584905564110160616386650005609772398477388446978649088347712653036931 + (1806200349861798666117313195218410707545421400206513232645755422600320825 : Int) * 5) * (44877252924527820550803081933250028048861992386942234893245441738563265184655 : Int) = (8984481586654873103491202952626097663310125584389479544812317124825654641056 : Int) * 5 * 8975450584905564110160616386650005609772398477388446978649088347712653036931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH3)) = N3.frac (8984481586654873103491202952626097663310125584389479544812317124825654641056) (44877252924527820550803081933250028048861992386942234893245441738563265184655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44877252924527820550803081933250028048861992386942234893245441738563265184655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44877252924527820550803081933250028048861992386942234893245441738563265184655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8984481586654873103491202952626097663310125584389479544812317124825654641056 : Int) * 44877252924527820550803081933250028048861992386942234893245441738563265184655 = (8984481586654873103491202952626097663310125584389479544812317124825654641056 : Int) * 44877252924527820550803081933250028048861992386942234893245441738563265184655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH3)) = q11EdgeS004G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 2 3 q11EdgeS004G007082P01LogH3 q11EdgeS004G007082P01LogH2 q11EdgeS004G007082P01LogH3_exact hBridge32
theorem q11EdgeS004G007082P01LogH1_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 1 5 = q11EdgeS004G007082P01LogH1 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH1 = N3.frac (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873) (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH2 = N3.frac (8984481586654873103491202952626097663310125584389479544812317124825654641056) (44877252924527820550803081933250028048861992386942234893245441738563265184655) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44877252924527820550803081933250028048861992386942234893245441738563265184655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (8984481586654873103491202952626097663310125584389479544812317124825654641056 : Int) * (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) = (11358704928631586353038782488809323634043473374696868536644351604460782418526157042548384871493920 : Int) * 4492351072171994099885089 * 44877252924527820550803081933250028048861992386942234893245441738563265184655 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH2) = N3.frac (11358704928631586353038782488809323634043473374696868536644351604460782418526157042548384871493920) (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 + (11358704928631586353038782488809323634043473374696868536644351604460782418526157042548384871493920 : Int) * 3) * (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) = (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873 : Int) * 3 * 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH2)) = N3.frac (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873) (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873 : Int) * 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 = (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873 : Int) * 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH2)) = q11EdgeS004G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 1 4 q11EdgeS004G007082P01LogH2 q11EdgeS004G007082P01LogH1 q11EdgeS004G007082P01LogH2_exact hBridge32
theorem q11EdgeS004G007082P01LogH0_exact : hsum (q11EdgeS004G007082P01LogY ^ 2) 0 6 = q11EdgeS004G007082P01LogH0 := by
  have hBridge1 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt2 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge6 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge8 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P01LogH0 = N3.frac (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876) (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P01LogH1 = N3.frac (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873) (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859) := rfl
  have hInt19 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6321291228145691272225 : Int) * (13451650391037719084172605182057213318057877178757554745631522137512771100366130445911616862862567873 : Int) * (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) = (85031799620949291522904686806580874252030576157427584444646294103868432415993814994842386846475199275806728912747782227425 : Int) * 4492351072171994099885089 * 40320875058327262493458699198705211983271501116148573631284633357724930953842812866607205433973221859 := rfl
  have hBridge23 : ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH1) = N3.frac (85031799620949291522904686806580874252030576157427584444646294103868432415993814994842386846475199275806728912747782227425) (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 + (85031799620949291522904686806580874252030576157427584444646294103868432415993814994842386846475199275806728912747782227425 : Int) * 1) * (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) = (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876 : Int) * 1 * 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH1)) = N3.frac (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876) (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876 : Int) * 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 = (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876 : Int) * 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P01LogY ^ 2) * q11EdgeS004G007082P01LogH1)) = q11EdgeS004G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 0 5 q11EdgeS004G007082P01LogH1 q11EdgeS004G007082P01LogH0 q11EdgeS004G007082P01LogH1_exact hBridge32
theorem q11EdgeS004G007082P01LogP0_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P01LogP0 := by
  have hBridge1 : q11EdgeS004G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P01LogP1_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P01LogP1 := by
  have hBridge1 : q11EdgeS004G007082P01LogP1 = N3.frac (6321291228145691272225) (4492351072171994099885089) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6321291228145691272225 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 1 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP0 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6321291228145691272225 : Int) * 4492351072171994099885089 = (6321291228145691272225 : Int) * 4492351072171994099885089 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP0 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 0 q11EdgeS004G007082P01LogP0 q11EdgeS004G007082P01LogP1 q11EdgeS004G007082P01LogP0_exact hBridge19
theorem q11EdgeS004G007082P01LogP2_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P01LogP2 := by
  have hBridge1 : q11EdgeS004G007082P01LogP2 = N3.frac (39958722791031661906245331031402539056450625) (20181218155644864942022491262326097971963004537921) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP1 = N3.frac (6321291228145691272225) (4492351072171994099885089) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20181218155644864942022491262326097971963004537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6321291228145691272225 : Int) * (6321291228145691272225 : Int) * (20181218155644864942022491262326097971963004537921 : Int) = (39958722791031661906245331031402539056450625 : Int) * 4492351072171994099885089 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP1 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (39958722791031661906245331031402539056450625) (20181218155644864942022491262326097971963004537921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20181218155644864942022491262326097971963004537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20181218155644864942022491262326097971963004537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39958722791031661906245331031402539056450625 : Int) * 20181218155644864942022491262326097971963004537921 = (39958722791031661906245331031402539056450625 : Int) * 20181218155644864942022491262326097971963004537921 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP1 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 1 q11EdgeS004G007082P01LogP1 q11EdgeS004G007082P01LogP2 q11EdgeS004G007082P01LogP1_exact hBridge19
theorem q11EdgeS004G007082P01LogP3_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P01LogP3 := by
  have hBridge1 : q11EdgeS004G007082P01LogP3 = N3.frac (252590723866853758638121875108138013625400039968847042649146390625) (90661117019248122324854710976262682926993924014024716956051397451642959969) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP2 = N3.frac (39958722791031661906245331031402539056450625) (20181218155644864942022491262326097971963004537921) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (20181218155644864942022491262326097971963004537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90661117019248122324854710976262682926993924014024716956051397451642959969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39958722791031661906245331031402539056450625 : Int) * (6321291228145691272225 : Int) * (90661117019248122324854710976262682926993924014024716956051397451642959969 : Int) = (252590723866853758638121875108138013625400039968847042649146390625 : Int) * 20181218155644864942022491262326097971963004537921 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP2 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (252590723866853758638121875108138013625400039968847042649146390625) (90661117019248122324854710976262682926993924014024716956051397451642959969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90661117019248122324854710976262682926993924014024716956051397451642959969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90661117019248122324854710976262682926993924014024716956051397451642959969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252590723866853758638121875108138013625400039968847042649146390625 : Int) * 90661117019248122324854710976262682926993924014024716956051397451642959969 = (252590723866853758638121875108138013625400039968847042649146390625 : Int) * 90661117019248122324854710976262682926993924014024716956051397451642959969 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP2 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 2 q11EdgeS004G007082P01LogP2 q11EdgeS004G007082P01LogP3 q11EdgeS004G007082P01LogP2_exact hBridge19
theorem q11EdgeS004G007082P01LogP4_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P01LogP4 := by
  have hBridge1 : q11EdgeS004G007082P01LogP4 = N3.frac (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625) (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP3 = N3.frac (252590723866853758638121875108138013625400039968847042649146390625) (90661117019248122324854710976262682926993924014024716956051397451642959969) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (90661117019248122324854710976262682926993924014024716956051397451642959969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (252590723866853758638121875108138013625400039968847042649146390625 : Int) * (6321291228145691272225 : Int) * (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 : Int) = (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625 : Int) * 90661117019248122324854710976262682926993924014024716956051397451642959969 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP3 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625) (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625 : Int) * 407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 = (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625 : Int) * 407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP3 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 3 q11EdgeS004G007082P01LogP3 q11EdgeS004G007082P01LogP4 q11EdgeS004G007082P01LogP3_exact hBridge19
theorem q11EdgeS004G007082P01LogP5_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P01LogP5 := by
  have hBridge1 : q11EdgeS004G007082P01LogP5 = N3.frac (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625) (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP4 = N3.frac (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625) (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1596699527090513168350384631119995436312692937301891120369418135755656909460423062890625 : Int) * (6321291228145691272225 : Int) * (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 : Int) = (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625 : Int) * 407281566245729924176350496956618302861328294102510844760450841997221524786291039056638438727002241 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP4 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625) (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625 : Int) * 1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 = (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625 : Int) * 1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP4 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 4 q11EdgeS004G007082P01LogP4 q11EdgeS004G007082P01LogP5 q11EdgeS004G007082P01LogP4_exact hBridge19
theorem q11EdgeS004G007082P01LogP6_exact : (q11EdgeS004G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P01LogP6 := by
  have hBridge1 : q11EdgeS004G007082P01LogP6 = N3.frac (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625) (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961) := rfl
  have hBridge2 : q11EdgeS004G007082P01LogP5 = N3.frac (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625) (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449) := rfl
  have hBridge3 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hInt4 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge8 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge10 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge9.trans hBridge8
  have hInt11 : (1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10093202714581634438574646315349926108439417991376588523953579657241398313330991937499300810256766342275390625 : Int) * (6321291228145691272225 : Int) * (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 : Int) = (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625 : Int) * 1829651780799893866682330437143713544045486521443725490299835488130720572376455272161586655897548720407970868506219545484449 * 4492351072171994099885089 := rfl
  have hBridge15 : (q11EdgeS004G007082P01LogP5 * (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625) (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625 : Int) * 8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 = (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625 : Int) * 8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 := rfl
  have hBridge19 : (q11EdgeS004G007082P01LogP5 * (q11EdgeS004G007082P01LogY ^ 2)) = q11EdgeS004G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01LogY ^ 2) 5 q11EdgeS004G007082P01LogP5 q11EdgeS004G007082P01LogP6 q11EdgeS004G007082P01LogP5_exact hBridge19
def q11EdgeS004G007082P01LogPositive : QI := ⟨((720859538391 : Rat) / 549755813888), ((90107442299 : Rat) / 68719476736)⟩
theorem q11EdgeS004G007082P01LogPositive_exact : logPos q11EdgeS004G007082P01LogArgument q11EdgeS004G007082P01LogK = q11EdgeS004G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P01LogArgument q11EdgeS004G007082P01LogK q11EdgeS004G007082P01LogDown q11EdgeS004G007082P01LogUp q11EdgeS004G007082P01LogY q11EdgeS004G007082P01LogH0 q11EdgeS004G007082P01LogP6 q11EdgeS004G007082P01LogPositive
    q11EdgeS004G007082P01LogDown_exact q11EdgeS004G007082P01LogUp_exact q11EdgeS004G007082P01LogY_exact q11EdgeS004G007082P01LogH0_exact q11EdgeS004G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01LogDown = N3.frac (1020005079441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P01LogUp = N3.frac (510002539721) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082P01LogY = N3.frac (-79506548335) (2119516707217) := rfl
  have hBridge7 : q11EdgeS004G007082P01LogH0 = N3.frac (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876) (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451) := rfl
  have hBridge8 : q11EdgeS004G007082P01LogP6 = N3.frac (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625) (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1020005079441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020005079440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2119516707217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119516707216 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-79506548335 : Int) * 1 < (0 : Int) * 2119516707217 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79506548334 rfl
  have hBridge16 : q11EdgeS004G007082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082P01LogY) = N3.frac (79506548335) (2119516707217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-79506548335) (2119516707217))
  have hInt18 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-79506548335 : Int) * (181220558098810442093073617964034221734755196199086251124128359619045205097685065758991921320703798519664922711028482785187876 : Int) * (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) = (-14408221061778748120275676175370811141948421555995059307834459508795879785649086077374944653359053593221840625528425304122255285249986460 : Int) * 2119516707217 * 181135526299189492801550713277227640860503165622928823539683713324941336665269071943997078933857323320389115982115735002960451 := rfl
  have hBridge22 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0) = N3.frac (-14408221061778748120275676175370811141948421555995059307834459508795879785649086077374944653359053593221840625528425304122255285249986460) (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14408221061778748120275676175370811141948421555995059307834459508795879785649086077374944653359053593221840625528425304122255285249986460 : Int) * (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) = (-28816442123557496240551352350741622283896843111990118615668919017591759571298172154749889306718107186443681251056850608244510570499972920 : Int) * 1 * 383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) = N3.frac (-28816442123557496240551352350741622283896843111990118615668919017591759571298172154749889306718107186443681251056850608244510570499972920) (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17421236459923959685072663517459440154976835565128577347883791913870039944436938441953297463437192864636790461116431857607677212524217989594862466510689731795537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79506548335 : Int) * (63802073783581165010776838456399823497039008999112490797535440227654429743619573549260215860904880327165353935406598961465087890625 : Int) * (17421236459923959685072663517459440154976835565128577347883791913870039944436938441953297463437192864636790461116431857607677212524217989594862466510689731795537 : Int) = (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 2119516707217 * 8219438139177801540618420132672840962978466900172563740280224921213244834561082000875939624875584415970724708635563775168562459136416675559736480961 := rfl
  have hBridge32 : ((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) = N3.frac (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375) (17421236459923959685072663517459440154976835565128577347883791913870039944436938441953297463437192864636790461116431857607677212524217989594862466510689731795537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2119516707217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-79506548335 : Int) * (-79506548335 : Int) * (4492351072171994099885089 : Int) = (6321291228145691272225 : Int) * 2119516707217 * 2119516707217 := rfl
  have hBridge37 : (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) = N3.frac (6321291228145691272225) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082P01LogY ^ 2) = (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogY) := pow_two q11EdgeS004G007082P01LogY
  have hBridge39 : (q11EdgeS004G007082P01LogY ^ 2) = N3.frac (6321291228145691272225) (4492351072171994099885089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4492351072171994099885089 - (6321291228145691272225 : Int) * 1) * (4492351072171994099885089 : Int) = (4486029780943848408612864 : Int) * 1 * 4492351072171994099885089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2)) = N3.frac (4486029780943848408612864) (4492351072171994099885089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17421236459923959685072663517459440154976835565128577347883791913870039944436938441953297463437192864636790461116431857607677212524217989594862466510689731795537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4492351072171994099885089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17396722634657777775081356177916161435383981686809560486163699895767144359095095866473370595243829915990578210004331543721999411301110438949992600506164012122112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4486029780943848408612864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 4492351072171994099885089 * (17396722634657777775081356177916161435383981686809560486163699895767144359095095866473370595243829915990578210004331543721999411301110438949992600506164012122112 : Int) = (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 17421236459923959685072663517459440154976835565128577347883791913870039944436938441953297463437192864636790461116431857607677212524217989594862466510689731795537 * (4486029780943848408612864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))) = N3.frac (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375) (17396722634657777775081356177916161435383981686809560486163699895767144359095095866473370595243829915990578210004331543721999411301110438949992600506164012122112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17396722634657777775081356177916161435383981686809560486163699895767144359095095866473370595243829915990578210004331543721999411301110438949992600506164012122112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * (8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 : Int) = (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 1 * 17396722634657777775081356177916161435383981686809560486163699895767144359095095866473370595243829915990578210004331543721999411301110438949992600506164012122112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2)))) = N3.frac (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375) (8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G007082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((510002539721 : Int) * 1099511627776 - (1020005079441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1020005079441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1020005079441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1020005079441 : Int) = (1 : Int) * 1099511627776 * (1020005079441 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) / q11EdgeS004G007082P01LogDown) = N3.frac (1) (1020005079441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28816442123557496240551352350741622283896843111990118615668919017591759571298172154749889306718107186443681251056850608244510570499972920 : Int) * 8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 - (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867) * (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) = (-21545236257853953620324503279438937266645779331439535476525579605732088723409617218048619012421672071360898862279627996578717426545442976885314243913659737299855 : Int) * 383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 * 8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) = N3.frac (-21545236257853953620324503279438937266645779331439535476525579605732088723409617218048619012421672071360898862279627996578717426545442976885314243913659737299855) (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21545236257853953620324503279438937266645779331439535476525579605732088723409617218048619012421672071360898862279627996578717426545442976885314243913659737299855 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) * (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Int) = (179474310318769444435057053562702116343585827736146664560565515543191866454444940223473033683022852861726487760511917002748916371626581127689771960644628147319387670474845269541 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogK : Rat) * L2.lo)) = N3.frac (179474310318769444435057053562702116343585827736146664560565515543191866454444940223473033683022852861726487760511917002748916371626581127689771960644628147319387670474845269541) (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28816442123557496240551352350741622283896843111990118615668919017591759571298172154749889306718107186443681251056850608244510570499972920 : Int) * 8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 + (5072682663147532225324939502632239356952800698368437221696494177335510322087951282246344855837567504569162826202787228207684812790999755859375 : Int) * 383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867) * (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) = (-21545236257853953285527447511701810395199772157711737917640733513415232091441001513904937754616887443102138377000172695013970897161485915178116599707675850581105 : Int) * 383919774261676419758667092236787212227190714030914890704390062596123048648461734692050165771355710860512484225579451714478484850397274867 * 8698361317328888887540678088958080717691990843404780243081849947883572179547547933236685297621914957995289105002165771860999705650555219474996300253082006061056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) = N3.frac (-21545236257853953285527447511701810395199772157711737917640733513415232091441001513904937754616887443102138377000172695013970897161485915178116599707675850581105) (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1020005079441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21545236257853953285527447511701810395199772157711737917640733513415232091441001513904937754616887443102138377000172695013970897161485915178116599707675850581105 : Int) * 1020005079441 + (1 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) * (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) = (-21545236257572537114904880639126178459420202397348764829432918210838631392138133656780763222143750957866195739478468906205679973340550026601589624021482741310577 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 * 1020005079441 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) / q11EdgeS004G007082P01LogDown)) = N3.frac (-21545236257572537114904880639126178459420202397348764829432918210838631392138133656780763222143750957866195739478468906205679973340550026601589624021482741310577) (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21545236257572537114904880639126178459420202397348764829432918210838631392138133656780763222143750957866195739478468906205679973340550026601589624021482741310577 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848) * (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Int) = (179474310318903634282046549072448889812463268039931036878099167272088089917176723927195115608476067162401080900372168180346308708536369207536416648518999504509819148887808856539 : Int) * 287045923471853333288842376935616663683835697832357748021701048280157881925069081796810614821523193613844540465071470471412990286468322242674877908351706200014848 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) / q11EdgeS004G007082P01LogDown)) + ((q11EdgeS004G007082P01LogK : Rat) * L2.hi)) = N3.frac (179474310318903634282046549072448889812463268039931036878099167272088089917176723927195115608476067162401080900372168180346308708536369207536416648518999504509819148887808856539) (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1441719076782 : Int) * 136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 ≤ (179474310318769444435057053562702116343585827736146664560565515543191866454444940223473033683022852861726487760511917002748916371626581127689771960644628147319387670474845269541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50853612987186629644041357773269892528151212494384229490547543894966848828562902542714401078102643043246969655767920687277605069866678937861383967427784559381817174758382370816 rfl
  have hInt115 : (179474310318769444435057053562702116343585827736146664560565515543191866454444940223473033683022852861726487760511917002748916371626581127689771960644628147319387670474845269541 : Int) * 1099511627776 < ((1441719076782 : Int)+1) * 136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86020549434923609999457242678970414175337947009723125637598173859472448811793677140975963197602309966284309176224929841159527902120245349302769087930962064618182825241617629183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogK : Rat) * L2.lo))) = N3.frac (1441719076782) 1099511627776 := root129_rdn_cert (1441719076782 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1441719076784 : Int)-1) * 136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 < (179474310318903634282046549072448889812463268039931036878099167272088089917176723927195115608476067162401080900372168180346308708536369207536416648518999504509819148887808856539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61522747659508971095260527650394049682885192752135832458565141427794322959622730629715979068481088127983292264104783287430169437265515867350731249230674777009615855145151627263 rfl
  have hInt119 : (179474310318903634282046549072448889812463268039931036878099167272088089917176723927195115608476067162401080900372168180346308708536369207536416648518999504509819148887808856539 : Int) * 1099511627776 ≤ (1441719076784 : Int) * 136874162422110239643498600452240306703489159504107355128145717754439297640356579683690364275704953009531278831992850528437132971986924287164153055358746624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75351414762601268548238072801846257020603966751971522669580576326644974680733849053974385207223864881547986567888067241006963534721408419813421806128071846990384144854848372736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) / q11EdgeS004G007082P01LogDown)) + ((q11EdgeS004G007082P01LogK : Rat) * L2.hi))) = N3.frac (1441719076784) 1099511627776 := root129_rup_cert (1441719076784 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082P01LogPositive.lo = N3.frac (720859538391) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G007082P01LogPositive.hi = N3.frac (90107442299) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1441719076782 : Int) * 549755813888 = (720859538391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogK : Rat) * L2.lo))) = q11EdgeS004G007082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1441719076784 : Int) * 68719476736 = (90107442299 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082P01LogY * q11EdgeS004G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P01LogY) * q11EdgeS004G007082P01LogP6) / ((1 : Rat) - (q11EdgeS004G007082P01LogY ^ 2))))) + ((q11EdgeS004G007082P01LogUp - q11EdgeS004G007082P01LogDown) / q11EdgeS004G007082P01LogDown)) + ((q11EdgeS004G007082P01LogK : Rat) * L2.hi))) = q11EdgeS004G007082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082P01LogValue : QI := ⟨((720859538391 : Rat) / 549755813888), ((90107442299 : Rat) / 68719476736)⟩
theorem q11EdgeS004G007082P01LogValue_exact : logI q11EdgeS004G007082P01LogArgument = q11EdgeS004G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P01LogArgument q11EdgeS004G007082P01LogK q11EdgeS004G007082P01LogPositive q11EdgeS004G007082P01LogValue q11EdgeS004G007082P01LogK_exact q11EdgeS004G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01LogArgument = N3.frac (44087478738741522261625952962428856036289) (11880993656205974713630991053308006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11880993656205974713630991053308006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11880993656205974713630991053308006249999 rfl
  have hInt7 : (0 : Int) * 11880993656205974713630991053308006250000 < (44087478738741522261625952962428856036289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44087478738741522261625952962428856036288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P01LogPositive.lo = N3.frac (720859538391) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G007082P01LogPositive.hi = N3.frac (90107442299) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G007082P01LogValue.lo = N3.frac (720859538391) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G007082P01LogValue.hi = N3.frac (90107442299) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (720859538391 : Int) * 549755813888 = (720859538391 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G007082P01LogPositive.lo = q11EdgeS004G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90107442299 : Int) * 68719476736 = (90107442299 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G007082P01LogPositive.hi = q11EdgeS004G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P01AtanMagnitude : Rat := ((198413215283307645983 : Rat) / 68699888935000000000)
def q11EdgeS004G007082P01AtanReduced : Rat := ((68699888935000000000 : Rat) / 198413215283307645983)
def q11EdgeS004G007082P01AtanRatio : Rat := ((76386340456692354017 : Rat) / 862352750068230583932)
def q11EdgeS004G007082P01AtanDown : Rat := ((48696817821 : Rat) / 549755813888)
def q11EdgeS004G007082P01AtanUp : Rat := ((97393635643 : Rat) / 1099511627776)
def q11EdgeS004G007082P01AtanIndex : Nat := 1
theorem q11EdgeS004G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P01AtanArgument = q11EdgeS004G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P01AtanArgument = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt5 : (0 : Int) * 68699888935000000000 ≤ (198413215283307645983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198413215283307645983 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P01AtanMagnitude = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hInt8 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198413215283307645983 : Int) * 68699888935000000000 = (198413215283307645983 : Int) * 68699888935000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P01AtanArgument = q11EdgeS004G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P01AtanMagnitude = q11EdgeS004G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P01AtanMagnitude = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt5 : (1 : Int) * 68699888935000000000 < (198413215283307645983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129713326348307645982 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68699888935000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68699888935000000000 * (198413215283307645983 : Int) = (68699888935000000000 : Int) * 1 * (198413215283307645983 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P01AtanMagnitude) = N3.frac (68699888935000000000) (198413215283307645983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P01AtanReduced = N3.frac (68699888935000000000) (198413215283307645983) := rfl
  have hInt14 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68699888935000000000 : Int) * 198413215283307645983 = (68699888935000000000 : Int) * 198413215283307645983 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P01AtanMagnitude) = q11EdgeS004G007082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P01AtanIndex_exact : atIdx q11EdgeS004G007082P01AtanReduced = q11EdgeS004G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P01AtanReduced = N3.frac (68699888935000000000) (198413215283307645983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198413215283307645983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198413215283307645982 rfl
  have hInt12 : (1 : Int) * 198413215283307645983 ≤ (68699888935000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351185896196692354017 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198413215283307645983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198413215283307645982 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (68699888935000000000 : Int) * 8 < (3 : Int) * 198413215283307645983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45640534369922937948 rfl
  have hBridge25 : q11EdgeS004G007082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082P01AtanIndex]
theorem q11EdgeS004G007082P01AtanRatio_exact : (q11EdgeS004G007082P01AtanReduced - (q11EdgeS004G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P01AtanReduced * ((q11EdgeS004G007082P01AtanIndex : Rat) / 4)) = q11EdgeS004G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P01AtanReduced = N3.frac (68699888935000000000) (198413215283307645983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793652861133230583932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68699888935000000000 : Int) * 4 - (1 : Int) * 198413215283307645983) * (793652861133230583932 : Int) = (76386340456692354017 : Int) * 198413215283307645983 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082P01AtanReduced - ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (76386340456692354017) (793652861133230583932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68699888935000000000 : Int) * (1 : Int) * (198413215283307645983 : Int) = (17174972233750000000 : Int) * 198413215283307645983 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082P01AtanReduced * ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (17174972233750000000) (198413215283307645983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198413215283307645983 + (17174972233750000000 : Int) * 1) * (198413215283307645983 : Int) = (215588187517057645983 : Int) * 1 * 198413215283307645983 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P01AtanReduced * ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (215588187517057645983) (198413215283307645983) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (793652861133230583932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198413215283307645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (862352750068230583932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215588187517057645983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76386340456692354017 : Int) * 198413215283307645983 * (862352750068230583932 : Int) = (76386340456692354017 : Int) * 793652861133230583932 * (215588187517057645983 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P01AtanReduced - ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P01AtanReduced * ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76386340456692354017) (862352750068230583932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P01AtanRatio = N3.frac (76386340456692354017) (862352750068230583932) := rfl
  have hInt35 : (862352750068230583932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (862352750068230583932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76386340456692354017 : Int) * 862352750068230583932 = (76386340456692354017 : Int) * 862352750068230583932 := rfl
  have hBridge38 : ((q11EdgeS004G007082P01AtanReduced - ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P01AtanReduced * ((q11EdgeS004G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P01AtanDown_exact : rdn q11EdgeS004G007082P01AtanRatio = q11EdgeS004G007082P01AtanDown := by
  have hBridge1 : q11EdgeS004G007082P01AtanRatio = N3.frac (76386340456692354017) (862352750068230583932) := rfl
  have hInt2 : 0 < (862352750068230583932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97393635642 : Int) * 862352750068230583932 ≤ (76386340456692354017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367593266970814671848 rfl
  have hInt4 : (76386340456692354017 : Int) * 1099511627776 < ((97393635642 : Int)+1) * 862352750068230583932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494759483097415912083 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P01AtanRatio) = N3.frac (97393635642) 1099511627776 := root129_rdn_cert (97393635642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97393635642 : Int) * 549755813888 = (48696817821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P01AtanRatio) = q11EdgeS004G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P01AtanUp_exact : rup q11EdgeS004G007082P01AtanRatio = q11EdgeS004G007082P01AtanUp := by
  have hBridge1 : q11EdgeS004G007082P01AtanRatio = N3.frac (76386340456692354017) (862352750068230583932) := rfl
  have hInt2 : 0 < (862352750068230583932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97393635643 : Int)-1) * 862352750068230583932 < (76386340456692354017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367593266970814671847 rfl
  have hInt4 : (76386340456692354017 : Int) * 1099511627776 ≤ (97393635643 : Int) * 862352750068230583932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494759483097415912084 rfl
  have hBridge5 : (rup q11EdgeS004G007082P01AtanRatio) = N3.frac (97393635643) 1099511627776 := root129_rup_cert (97393635643 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P01AtanUp = N3.frac (97393635643) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97393635643 : Int) * 1099511627776 = (97393635643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P01AtanRatio) = q11EdgeS004G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P01AtanH0 : Rat := ((968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G007082P01AtanH1 : Rat := ((3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G007082P01AtanH2 : Rat := ((2113896507913280989734891351710991315009237882625167027609537680250056213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G007082P01AtanH3 : Rat := ((998689924785226832377992902832725717558916903351 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G007082P01AtanH4 : Rat := ((3303203583347205261749615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P01AtanP1 : Rat := ((2371380065891663188041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G007082P01AtanP2 : Rat := ((5623443416908348843424610846237439725417681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G007082P01AtanP3 : Rat := ((13335321620526159864251601104787588468890424877148774100769152921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G007082P01AtanP4 : Rat := ((31623115863169845702799783132623065784184165065349843137609762088742675748729907417761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G007082P01AtanP5 : Rat := ((74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G007082P01AtanP6 : Rat := ((177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G007082P01AtanH6_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 6 0 = q11EdgeS004G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P01AtanH5_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 5 1 = q11EdgeS004G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2371380065891663188041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH6)) = q11EdgeS004G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 5 0 q11EdgeS004G007082P01AtanH6 q11EdgeS004G007082P01AtanH5 q11EdgeS004G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60ee105f924d997e : q11EdgeS004G007082P01AtanH4 = N3.frac (3303203583347205261749615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanH4_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 4 2 = q11EdgeS004G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH4 = N3.frac (3303203583347205261749615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60ee105f924d997e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2371380065891663188041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2371380065891663188041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH5) = N3.frac (-2371380065891663188041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2371380065891663188041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303203583347205261749615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH5)) = N3.frac (3303203583347205261749615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303203583347205261749615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303203583347205261749615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH5)) = q11EdgeS004G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 4 1 q11EdgeS004G007082P01AtanH5 q11EdgeS004G007082P01AtanH4 q11EdgeS004G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_512e907f5bc5d536 : q11EdgeS004G007082P01AtanH3 = N3.frac (998689924785226832377992902832725717558916903351) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanH3_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 3 3 = q11EdgeS004G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH3 = N3.frac (998689924785226832377992902832725717558916903351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_512e907f5bc5d536
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH4 = N3.frac (3303203583347205261749615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60ee105f924d997e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2371380065891663188041 : Int) * (3303203583347205261749615 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-870350125681274841005774237102694064933817135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH4) = N3.frac (-870350125681274841005774237102694064933817135) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-870350125681274841005774237102694064933817135 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998689924785226832377992902832725717558916903351 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH4)) = N3.frac (998689924785226832377992902832725717558916903351) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998689924785226832377992902832725717558916903351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998689924785226832377992902832725717558916903351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH4)) = q11EdgeS004G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 3 2 q11EdgeS004G007082P01AtanH4 q11EdgeS004G007082P01AtanH3 q11EdgeS004G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05a999c696cb9806 : q11EdgeS004G007082P01AtanH2 = N3.frac (2113896507913280989734891351710991315009237882625167027609537680250056213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanH2_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 2 4 = q11EdgeS004G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH2 = N3.frac (2113896507913280989734891351710991315009237882625167027609537680250056213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05a999c696cb9806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH3 = N3.frac (998689924785226832377992902832725717558916903351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_512e907f5bc5d536
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2371380065891663188041 : Int) * (998689924785226832377992902832725717558916903351 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2368273379642531359002690774066504869140736160662406276103956136025391 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH3) = N3.frac (-2368273379642531359002690774066504869140736160662406276103956136025391) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2368273379642531359002690774066504869140736160662406276103956136025391 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113896507913280989734891351710991315009237882625167027609537680250056213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH3)) = N3.frac (2113896507913280989734891351710991315009237882625167027609537680250056213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113896507913280989734891351710991315009237882625167027609537680250056213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113896507913280989734891351710991315009237882625167027609537680250056213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH3)) = q11EdgeS004G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 2 3 q11EdgeS004G007082P01AtanH3 q11EdgeS004G007082P01AtanH2 q11EdgeS004G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a14cc2c87ab8e647 : q11EdgeS004G007082P01AtanH1 = N3.frac (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanH1_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 1 5 = q11EdgeS004G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH1 = N3.frac (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a14cc2c87ab8e647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH2 = N3.frac (2113896507913280989734891351710991315009237882625167027609537680250056213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05a999c696cb9806
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2371380065891663188041 : Int) * (2113896507913280989734891351710991315009237882625167027609537680250056213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5012852040223552987235484098059601463880424321701730900355867252869763753947474649953039348733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH2) = N3.frac (-5012852040223552987235484098059601463880424321701730900355867252869763753947474649953039348733) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5012852040223552987235484098059601463880424321701730900355867252869763753947474649953039348733 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH2)) = N3.frac (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH2)) = q11EdgeS004G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 1 4 q11EdgeS004G007082P01AtanH2 q11EdgeS004G007082P01AtanH1 q11EdgeS004G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cdbb355973c2d95 : q11EdgeS004G007082P01AtanH0 = N3.frac (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanH0_exact : hsum (-q11EdgeS004G007082P01AtanDown ^ 2) 0 6 = q11EdgeS004G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge8 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (-2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P01AtanH0 = N3.frac (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cdbb355973c2d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P01AtanH1 = N3.frac (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a14cc2c87ab8e647
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2371380065891663188041 : Int) * (3197285697119760519640181660499874180460082325110329637102100441255275843212949028233111208010761 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2527326522370109990540154853002936913385650229151301260383932569099776728912774991227744898190785265976809617031503067 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH1) = N3.frac (-2527326522370109990540154853002936913385650229151301260383932569099776728912774991227744898190785265976809617031503067) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2527326522370109990540154853002936913385650229151301260383932569099776728912774991227744898190785265976809617031503067 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH1)) = N3.frac (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P01AtanDown ^ 2)) * q11EdgeS004G007082P01AtanH1)) = q11EdgeS004G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P01AtanDown ^ 2) 0 5 q11EdgeS004G007082P01AtanH1 q11EdgeS004G007082P01AtanH0 q11EdgeS004G007082P01AtanH1_exact hBridge33
theorem q11EdgeS004G007082P01AtanP0_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d82b73bb05e0506 : q11EdgeS004G007082P01AtanP1 = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP1_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP1 = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d82b73bb05e0506
  have hBridge2 : q11EdgeS004G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP0 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2371380065891663188041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2371380065891663188041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP0 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 0 q11EdgeS004G007082P01AtanP0 q11EdgeS004G007082P01AtanP1 q11EdgeS004G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba05e3c18e0e0cfc : q11EdgeS004G007082P01AtanP2 = N3.frac (5623443416908348843424610846237439725417681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP2_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP2 = N3.frac (5623443416908348843424610846237439725417681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba05e3c18e0e0cfc
  have hBridge2 : q11EdgeS004G007082P01AtanP1 = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d82b73bb05e0506
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2371380065891663188041 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5623443416908348843424610846237439725417681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP1 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (5623443416908348843424610846237439725417681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5623443416908348843424610846237439725417681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5623443416908348843424610846237439725417681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP1 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 1 q11EdgeS004G007082P01AtanP1 q11EdgeS004G007082P01AtanP2 q11EdgeS004G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6de7f51758385aed : q11EdgeS004G007082P01AtanP3 = N3.frac (13335321620526159864251601104787588468890424877148774100769152921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP3_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP3 = N3.frac (13335321620526159864251601104787588468890424877148774100769152921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6de7f51758385aed
  have hBridge2 : q11EdgeS004G007082P01AtanP2 = N3.frac (5623443416908348843424610846237439725417681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba05e3c18e0e0cfc
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5623443416908348843424610846237439725417681 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13335321620526159864251601104787588468890424877148774100769152921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP2 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (13335321620526159864251601104787588468890424877148774100769152921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13335321620526159864251601104787588468890424877148774100769152921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13335321620526159864251601104787588468890424877148774100769152921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP2 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 2 q11EdgeS004G007082P01AtanP2 q11EdgeS004G007082P01AtanP3 q11EdgeS004G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7bfaffea1c7be59 : q11EdgeS004G007082P01AtanP4 = N3.frac (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP4_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP4 = N3.frac (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7bfaffea1c7be59
  have hBridge2 : q11EdgeS004G007082P01AtanP3 = N3.frac (13335321620526159864251601104787588468890424877148774100769152921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6de7f51758385aed
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13335321620526159864251601104787588468890424877148774100769152921 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP3 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP3 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 3 q11EdgeS004G007082P01AtanP3 q11EdgeS004G007082P01AtanP4 q11EdgeS004G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e7ff64161224612 : q11EdgeS004G007082P01AtanP5 = N3.frac (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP5_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP5 = N3.frac (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e7ff64161224612
  have hBridge2 : q11EdgeS004G007082P01AtanP4 = N3.frac (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7bfaffea1c7be59
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31623115863169845702799783132623065784184165065349843137609762088742675748729907417761 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP4 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP4 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 4 q11EdgeS004G007082P01AtanP4 q11EdgeS004G007082P01AtanP5 q11EdgeS004G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a6da3ad95399530 : q11EdgeS004G007082P01AtanP6 = N3.frac (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanP6_exact : (q11EdgeS004G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P01AtanP6 = N3.frac (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a6da3ad95399530
  have hBridge2 : q11EdgeS004G007082P01AtanP5 = N3.frac (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e7ff64161224612
  have hBridge3 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48696817821 : Int) * (48696817821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2371380065891663188041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P01AtanDown ^ 2) = (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanDown) := pow_two q11EdgeS004G007082P01AtanDown
  have hBridge10 : (q11EdgeS004G007082P01AtanDown ^ 2) = N3.frac (2371380065891663188041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74990426579303408115089264562242108187356022072536958565844461801697528917908884935175308239228547286196201 : Int) * (2371380065891663188041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P01AtanP5 * (q11EdgeS004G007082P01AtanDown ^ 2)) = N3.frac (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P01AtanP5 * (q11EdgeS004G007082P01AtanDown ^ 2)) = q11EdgeS004G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P01AtanDown ^ 2) 5 q11EdgeS004G007082P01AtanP5 q11EdgeS004G007082P01AtanP6 q11EdgeS004G007082P01AtanP5_exact hBridge19
def q11EdgeS004G007082P01AtanSeries : QI := ⟨((185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891 : Rat) / (5005 * 2 ^ 507)), ((185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G007082P01AtanShifted : QI := ⟨((66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283 : Rat) / (477313995361328125 * 2 ^ 507)), ((66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G007082P01AtanPositive : QI := ⟨((247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Rat) / (477313995361328125 * 2 ^ 507)), ((247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G007082P01AtanValue : QI := ⟨((85038239621 : Rat) / 68719476736), ((680305916969 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ec973391d3259b01 : q11EdgeS004G007082P01AtanSeries.lo = N3.frac (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97fec35d67e23376 : q11EdgeS004G007082P01AtanSeries.hi = N3.frac (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanSeries_exact : atser q11EdgeS004G007082P01AtanRatio = q11EdgeS004G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P01AtanRatio q11EdgeS004G007082P01AtanDown q11EdgeS004G007082P01AtanUp q11EdgeS004G007082P01AtanH0 q11EdgeS004G007082P01AtanP6 q11EdgeS004G007082P01AtanSeries
    q11EdgeS004G007082P01AtanDown_exact q11EdgeS004G007082P01AtanUp_exact q11EdgeS004G007082P01AtanH0_exact q11EdgeS004G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01AtanDown = N3.frac (48696817821) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082P01AtanUp = N3.frac (97393635643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P01AtanH0 = N3.frac (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cdbb355973c2d95
  have hBridge7 : q11EdgeS004G007082P01AtanP6 = N3.frac (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a6da3ad95399530
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48696817821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48696817821 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48696817821 : Int) * (968338106156789857800015393214535707243779125395117304637862016911514807720778494474019775622173536123498504064128443173 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (47154984344649354167467845454363924904749702104928742026874525016475657668722594581695996231024281616653369209576890898339932186033 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) = N3.frac (47154984344649354167467845454363924904749702104928742026874525016475657668722594581695996231024281616653369209576890898339932186033) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48696817821 : Int) * (177830802722872446426938126867328891335932238261744825886652815234818299259135616602187968559194680979210901501759888415882832241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) = N3.frac (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat)) = N3.frac (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((47154984344649354167467845454363924904749702104928742026874525016475657668722594581695996231024281616653369209576890898339932186033 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) - ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat))) = N3.frac (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((47154984344649354167467845454363924904749702104928742026874525016475657668722594581695996231024281616653369209576890898339932186033 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8659794203157910273473188350897300458275797517832953499791696938966720055059186391609250534925179234116847158768376597073534564521482166861 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185272353817756574584493449329714672074143107980451217828214686417961781297463777474009486319195314924121018488983048956284715405954312433061716274608870861 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) + ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat))) = N3.frac (185272353817756574584493449329714672074143107980451217828214686417961781297463777474009486319195314924121018488983048956284715405954312433061716274608870861) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97393635643 : Int) * 549755813888 - (48696817821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G007082P01AtanUp - q11EdgeS004G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((185272353817756574584493449329714672074143107980451217828214686417961781297463777474009486319195314924121018488983048956284715405954312433061716274608870861 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) + ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P01AtanUp - q11EdgeS004G007082P01AtanDown)) = N3.frac (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082P01AtanSeries.lo = N3.frac (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec973391d3259b01
  have hBridge52 : q11EdgeS004G007082P01AtanSeries.hi = N3.frac (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97fec35d67e23376
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) - ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat))) = q11EdgeS004G007082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanH0) + ((q11EdgeS004G007082P01AtanDown * q11EdgeS004G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P01AtanUp - q11EdgeS004G007082P01AtanDown)) = q11EdgeS004G007082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0fadb9cc82e8af1 : q11EdgeS004G007082P01AtanShifted.lo = N3.frac (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4167b11233d80818 : q11EdgeS004G007082P01AtanShifted.hi = N3.frac (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanShifted_exact : atanS q11EdgeS004G007082P01AtanReduced = q11EdgeS004G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P01AtanReduced q11EdgeS004G007082P01AtanRatio q11EdgeS004G007082P01AtanIndex q11EdgeS004G007082P01AtanSeries q11EdgeS004G007082P01AtanShifted
    q11EdgeS004G007082P01AtanIndex_exact q11EdgeS004G007082P01AtanRatio_exact q11EdgeS004G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P01AtanSeries.lo = N3.frac (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec973391d3259b01
  have hBridge9 : q11EdgeS004G007082P01AtanSeries.hi = N3.frac (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97fec35d67e23376
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (185272353817749906542957017738804097719112917059098345464125955043766941690820773099567090745673775801209126100972778983972463755974565811447034733340387891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082P01AtanSeries.lo) = N3.frac (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (185272353819663844054016342532603453096495988517593763446383409636962035274871612624496904157171649402372089938647957866228885345845879464101125194037335501 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082P01AtanSeries.hi) = N3.frac (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P01AtanShifted.lo = N3.frac (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0fadb9cc82e8af1
  have hBridge21 : q11EdgeS004G007082P01AtanShifted.hi = N3.frac (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4167b11233d80818
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082P01AtanSeries.lo) = q11EdgeS004G007082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082P01AtanSeries.hi) = q11EdgeS004G007082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ac95e1764476df21 : q11EdgeS004G007082P01AtanPositive.lo = N3.frac (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_323370b1ffa9b8c2 : q11EdgeS004G007082P01AtanPositive.hi = N3.frac (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P01AtanPositive_exact : atanP q11EdgeS004G007082P01AtanMagnitude = q11EdgeS004G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P01AtanMagnitude q11EdgeS004G007082P01AtanReduced q11EdgeS004G007082P01AtanShifted q11EdgeS004G007082P01AtanPositive
    q11EdgeS004G007082P01AtanReduced_exact q11EdgeS004G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01AtanMagnitude = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt7 : (1 : Int) * 68699888935000000000 < (198413215283307645983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129713326348307645982 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P01AtanShifted.lo = N3.frac (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0fadb9cc82e8af1
  have hBridge24 : q11EdgeS004G007082P01AtanShifted.hi = N3.frac (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4167b11233d80818
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (66662647626505688187825761365160813777588385357993943880351147900888435900345521216663845144310556457796649276509817217437264562542664364083335335665136544005356960320061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P01AtanShifted.hi) = N3.frac (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (66662647626323160882675399854704297127141153001612843776590467348029210471047121187572579683136997744375418946846491587179590375787457891644830129827499630094360639993283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P01AtanShifted.lo) = N3.frac (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P01AtanPositive.lo = N3.frac (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac95e1764476df21
  have hBridge46 : q11EdgeS004G007082P01AtanPositive.hi = N3.frac (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_323370b1ffa9b8c2
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P01AtanShifted.hi) = q11EdgeS004G007082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P01AtanShifted.lo) = q11EdgeS004G007082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P01AtanValue_exact : atanI q11EdgeS004G007082P01AtanArgument = q11EdgeS004G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P01AtanArgument q11EdgeS004G007082P01AtanMagnitude q11EdgeS004G007082P01AtanPositive q11EdgeS004G007082P01AtanValue
    q11EdgeS004G007082P01AtanMagnitude_exact q11EdgeS004G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01AtanArgument = N3.frac (198413215283307645983) (68699888935000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68699888935000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68699888934999999999 rfl
  have hInt7 : (0 : Int) * 68699888935000000000 ≤ (198413215283307645983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198413215283307645983 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P01AtanPositive.lo = N3.frac (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac95e1764476df21
  have hBridge10 : q11EdgeS004G007082P01AtanPositive.hi = N3.frac (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_323370b1ffa9b8c2
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1360611833936 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61647975046856345375123628787842541037616783078287040881559741387429735033206880844274865122461061907313600616639457789273116398928044417798625437757572440225656428560384 rfl
  have hInt13 : (247483578752353048384073227185530897064010909535831014858361177493434170900119724722580484658476544121178459583053077400757033607212816530652772682708004516968559594206659 : Int) * 1099511627776 < ((1360611833936 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138343724080587380936107016141626865173861408333401670927081290074010080042542583843112425064198487733069551898722336099900862714989880292063548397506427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P01AtanPositive.lo) = N3.frac (1360611833936) 1099511627776 := root129_rdn_cert (1360611833936 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1360611833938 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62347171418319265107314103009958013365694045031979460563665067041023405199157053688523036488235922040013271400597904527632799662067316236761170055060171359772639003410431 rfl
  have hInt17 : (247483578752535575690223547191624632346014295116859461993179249003351839888461329908978949195028850158036626363649700779216623556544831972537147784115231054428866783709757 : Int) * 1099511627776 ≤ (1360611833938 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137644527709124461203916541919511392845784146379709251244975964420416409876592410998864253698423627600369881114763889361541179451850608473101003780203828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G007082P01AtanPositive.hi) = N3.frac (1360611833938) 1099511627776 := root129_rup_cert (1360611833938 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P01AtanValue.lo = N3.frac (85038239621) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G007082P01AtanValue.hi = N3.frac (680305916969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1360611833936 : Int) * 68719476736 = (85038239621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P01AtanPositive.lo) = q11EdgeS004G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1360611833938 : Int) * 549755813888 = (680305916969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P01AtanPositive.hi) = q11EdgeS004G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P01 : EV := ⟨⟨((84148202953 : Rat) / 549755813888), ((84148202955 : Rat) / 549755813888)⟩, ⟨((720859538391 : Rat) / 1099511627776), ((90107442299 : Rat) / 137438953472)⟩, ⟨((85038239621 : Rat) / 68719476736), ((680305916969 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G007082P01AtU_exact : edge q11EdgeS004G007082P01U q11EdgeS004G007082Y = q11EdgeS004G007082P01 := by
  refine q11Edge082_exact q11EdgeS004G007082P01U q11EdgeS004G007082Y q11EdgeS004G007082P01LogArgument q11EdgeS004G007082P01AtanArgument q11EdgeS004G007082P01LogValue q11EdgeS004G007082P01AtanValue q11EdgeS004G007082P01
    q11EdgeS004G007082P01LogArgument_exact q11EdgeS004G007082P01AtanArgument_exact q11EdgeS004G007082P01LogValue_exact q11EdgeS004G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P01U = N3.frac (198413215283307645983) (108999970900023522500) := rfl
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
  have hInt17 : 0 < (108999970900023522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108999970900023522499 rfl
  have hInt18 : (0 : Int) * 108999970900023522500 ≤ (198413215283307645983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198413215283307645983 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P01LogValue.lo = N3.frac (720859538391) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G007082P01LogValue.hi = N3.frac (90107442299) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (720859538391 : Int) * (1099511627776 : Int) = (720859538391 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) = N3.frac (720859538391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (90107442299 : Int) * (137438953472 : Int) = (90107442299 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) = N3.frac (90107442299) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P01AtanValue.lo = N3.frac (85038239621) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G007082P01AtanValue.hi = N3.frac (680305916969) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((720859538391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-378652089385 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-378652089385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (198413215283307645983 : Int) * (-378652089385 : Int) * (23969347086364298996132872192000 : Int) = (-15025915705724050973041770438091 : Int) * 108999970900023522500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-15025915705724050973041770438091) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (23407565514027635738411008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (85038239621 : Int) * (23407565514027635738411008 : Int) = (18256617553720676542609375 : Int) * 43599988360009409 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.lo) = N3.frac (18256617553720676542609375) (23407565514027635738411008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (23407565514027635738411008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15025915705724050973041770438091 : Int) * 23407565514027635738411008 + (18256617553720676542609375 : Int) * 23969347086364298996132872192000) * (23969347086364298996132872192000 : Int) = (3668860669285921806590229561909 : Int) * 23969347086364298996132872192000 * 23407565514027635738411008 := rfl
  have hBridge57 : ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.lo)) = N3.frac (3668860669285921806590229561909) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((90107442299 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-47331511173 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-47331511173) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (108999970900023522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (198413215283307645983 : Int) * (-47331511173 : Int) * (14980841928977686872583045120000 : Int) = (-9391197316052730206240693068059 : Int) * 108999970900023522500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-9391197316052730206240693068059) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (680305916969 : Int) * (187260524112221085907288064 : Int) = (146052940429980099493796875 : Int) * 43599988360009409 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.hi) = N3.frac (146052940429980099493796875) (187260524112221085907288064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9391197316052730206240693068059 : Int) * 187260524112221085907288064 + (146052940429980099493796875 : Int) * 14980841928977686872583045120000) * (14980841928977686872583045120000 : Int) = (2293037918345677753263056931941 : Int) * 14980841928977686872583045120000 * 187260524112221085907288064 := rfl
  have hBridge77 : ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.hi)) = N3.frac (2293037918345677753263056931941) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23969347086364298996132872192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (168296405906 : Int) * 23969347086364298996132872192000 ≤ (3668860669285921806590229561909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21344191484351767097627990032384 rfl
  have hInt80 : (3668860669285921806590229561909 : Int) * 1099511627776 < ((168296405906 : Int)+1) * 23969347086364298996132872192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625155602012531898504882159615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.lo))) = N3.frac (168296405906) 1099511627776 := root129_rdn_cert (168296405906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14980841928977686872583045120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((168296405910 : Int)-1) * 14980841928977686872583045120000 < (2293037918345677753263056931941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14551380232077297937427743113215 rfl
  have hInt84 : (2293037918345677753263056931941 : Int) * 1099511627776 ≤ (168296405910 : Int) * 14980841928977686872583045120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429461696900388935155302006784 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.hi))) = N3.frac (168296405910) 1099511627776 := root129_rup_cert (168296405910 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P01.g.lo = N3.frac (84148202953) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (168296405906 : Int) * 549755813888 = (84148202953 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.lo))) = q11EdgeS004G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P01.g.hi = N3.frac (84148202955) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (168296405910 : Int) * 549755813888 = (84148202955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P01AtanValue.hi))) = q11EdgeS004G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P01.l.lo = N3.frac (720859538391) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (720859538391 : Int) * 1099511627776 = (720859538391 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.lo) = q11EdgeS004G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P01.l.hi = N3.frac (90107442299) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (90107442299 : Int) * 137438953472 = (90107442299 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P01LogValue.hi) = q11EdgeS004G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P01.a.lo = N3.frac (85038239621) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85038239621 : Int) * 68719476736 = (85038239621 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G007082P01AtanValue.lo = q11EdgeS004G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P01.a.hi = N3.frac (680305916969) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (680305916969 : Int) * 549755813888 = (680305916969 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G007082P01AtanValue.hi = q11EdgeS004G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P01_exact : edge (q11EdgeS004G007082X - pinnedEdge 1) q11EdgeS004G007082Y = q11EdgeS004G007082P01 := by
  rw [q11EdgeS004G007082P01U_exact]
  exact q11EdgeS004G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
