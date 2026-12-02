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
def q11EdgeS004G007082P00U : Rat := ((424076423291621172591 : Rat) / 217999941800047045000)
def q11EdgeS004G007082P00LogArgument : Rat := ((198719511750539598308856752289349809653281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082P00AtanArgument : Rat := ((1851862110443760579 : Rat) / 599999030000000000)
theorem q11EdgeS004G007082P00U_exact : q11EdgeS004G007082X - pinnedEdge 0 = q11EdgeS004G007082P00U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (8 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (424076423291621172591 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 0) = N3.frac (424076423291621172591) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P00U = N3.frac (424076423291621172591) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (424076423291621172591 : Int) * 217999941800047045000 = (424076423291621172591 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 0) = q11EdgeS004G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P00LogArgument_exact : q11EdgeS004G007082P00U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P00LogArgument := by
  have hBridge1 : q11EdgeS004G007082P00U = N3.frac (424076423291621172591) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (424076423291621172591 : Int) * (424076423291621172591 : Int) * (47523974624823898854523964213232025000000 : Int) = (179840812791814256571956752289349809653281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082P00U * q11EdgeS004G007082P00U) = N3.frac (179840812791814256571956752289349809653281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00U ^ 2) = (q11EdgeS004G007082P00U * q11EdgeS004G007082P00U) := pow_two q11EdgeS004G007082P00U
  have hBridge8 : (q11EdgeS004G007082P00U ^ 2) = N3.frac (179840812791814256571956752289349809653281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((179840812791814256571956752289349809653281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P00U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P00LogArgument = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 = (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P00U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P00AtanArgument_exact : q11EdgeS004G007082P00U / q11EdgeS004G007082Y = q11EdgeS004G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P00U = N3.frac (424076423291621172591) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (424076423291621172591 : Int) * 43599988360009409 * (599999030000000000 : Int) = (1851862110443760579 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P00U / q11EdgeS004G007082Y) = N3.frac (1851862110443760579) (599999030000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P00AtanArgument = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hInt10 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1851862110443760579 : Int) * 599999030000000000 = (1851862110443760579 : Int) * 599999030000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P00U / q11EdgeS004G007082Y) = q11EdgeS004G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P00LogK : Int := 2
def q11EdgeS004G007082P00LogDown : Rat := ((574695234249 : Rat) / 549755813888)
def q11EdgeS004G007082P00LogUp : Rat := ((1149390468499 : Rat) / 1099511627776)
def q11EdgeS004G007082P00LogY : Rat := ((24939420361 : Rat) / 1124451048137)
theorem q11EdgeS004G007082P00LogK_exact : logRed q11EdgeS004G007082P00LogArgument = q11EdgeS004G007082P00LogK := by
  have hBridge1 : q11EdgeS004G007082P00LogArgument = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9291245644838684952446882814620394686879 : Int) * 198719511750539598308856752289349809653281 + (38850954968994507146030232886139246358942 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P00LogArgument.num = (198719511750539598308856752289349809653281 : Int) ∧ q11EdgeS004G007082P00LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-9291245644838684952446882814620394686879) (38850954968994507146030232886139246358942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 198719511750539598308856752289349809653281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (198719511750539598308856752289349809653281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 198719511750539598308856752289349809653281 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198719511750539598308856752289349809653281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P00LogArgument / pow2z (2 : Int)) = N3.frac (198719511750539598308856752289349809653281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (190095898499295595418095856852928100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190095898499295595418095856852928099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (198719511750539598308856752289349809653281 : Int) * 3 ≤ (4 : Int) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164225058745563586745813170543662971040157 rfl
  have hBridge42 : (q11EdgeS004G007082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (190095898499295595418095856852928100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190095898499295595418095856852928099999999 rfl
  have hInt45 : (2 : Int) * 190095898499295595418095856852928100000000 ≤ (198719511750539598308856752289349809653281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215966738253027604090378543162193228959843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 198719511750539598308856752289349809653281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G007082P00LogDown_exact : rdn (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK) = q11EdgeS004G007082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogArgument = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198719511750539598308856752289349809653281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK) = N3.frac (198719511750539598308856752289349809653281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149390468498 : Int) * 190095898499295595418095856852928100000000 ≤ (198719511750539598308856752289349809653281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34133442323205412012051018445756689133056 rfl
  have hInt18 : (198719511750539598308856752289349809653281 : Int) * 1099511627776 < ((1149390468498 : Int)+1) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155962456176090183406044838407171410866943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK)) = N3.frac (1149390468498) 1099511627776 := root129_rdn_cert (1149390468498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P00LogDown = N3.frac (574695234249) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149390468498 : Int) * 549755813888 = (574695234249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK)) = q11EdgeS004G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P00LogUp_exact : rup (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK) = q11EdgeS004G007082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogArgument = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198719511750539598308856752289349809653281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (198719511750539598308856752289349809653281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK) = N3.frac (198719511750539598308856752289349809653281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149390468499 : Int)-1) * 190095898499295595418095856852928100000000 < (198719511750539598308856752289349809653281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34133442323205412012051018445756689133055 rfl
  have hInt18 : (198719511750539598308856752289349809653281 : Int) * 1099511627776 ≤ (1149390468499 : Int) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155962456176090183406044838407171410866944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK)) = N3.frac (1149390468499) 1099511627776 := root129_rup_cert (1149390468499 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P00LogUp = N3.frac (1149390468499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149390468499 : Int) * 1099511627776 = (1149390468499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P00LogArgument / pow2z q11EdgeS004G007082P00LogK)) = q11EdgeS004G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P00LogY_exact : logCoordinate q11EdgeS004G007082P00LogDown = q11EdgeS004G007082P00LogY := by
  have hBridge1 : q11EdgeS004G007082P00LogDown = N3.frac (574695234249) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((574695234249 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (24939420361 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P00LogDown - (1 : Rat)) = N3.frac (24939420361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((574695234249 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1124451048137 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P00LogDown + (1 : Rat)) = N3.frac (1124451048137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24939420361 : Int) * 549755813888 * (1124451048137 : Int) = (24939420361 : Int) * 549755813888 * (1124451048137 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P00LogDown - (1 : Rat)) / (q11EdgeS004G007082P00LogDown + (1 : Rat))) = N3.frac (24939420361) (1124451048137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P00LogDown = ((q11EdgeS004G007082P00LogDown - (1 : Rat)) / (q11EdgeS004G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P00LogDown = N3.frac (24939420361) (1124451048137) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt23 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24939420361 : Int) * 1124451048137 = (24939420361 : Int) * 1124451048137 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P00LogDown = q11EdgeS004G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P00LogH0 : Rat := ((11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132 : Rat) / 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785)
def q11EdgeS004G007082P00LogH1 : Rat := ((2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107 : Rat) / 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265)
def q11EdgeS004G007082P00LogH2 : Rat := ((1401293751576073397370985517907953723484351211623932923434025469593851740512 : Rat) / 7004006824337102704410520295934608650828087612692340160169119224090967800185)
def q11EdgeS004G007082P00LogH3 : Rat := ((158330143717439722006707882042534171019360032303695 : Rat) / 1107886955754300425134341937250976469820385395593173)
def q11EdgeS004G007082P00LogH4 : Rat := ((13913889528411860755211348 : Rat) / 125174625805983391225906131)
def q11EdgeS004G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P00LogP1 : Rat := ((621974687942661370321 : Rat) / 1264390159656397891170769)
def q11EdgeS004G007082P00LogP2 : Rat := ((386852512441370991393400588149465499643041 : Rat) / 1598682475835931349400204815657974703925520051361)
def q11EdgeS004G007082P00LogP3 : Rat := ((240612470705556247712894504598721008978841539160388965411586161 : Rat) / 2021358390862078702571578728985457042086028171051180421405229213301866609)
def q11EdgeS004G007082P00LogP4 : Rat := ((149654866382201097683743147539389616046279938489847679760174174599759889298419727681 : Rat) / 2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321)
def q11EdgeS004G007082P00LogP5 : Rat := ((93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601 : Rat) / 3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849)
def q11EdgeS004G007082P00LogP6 : Rat := ((57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921 : Rat) / 4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881)
theorem q11EdgeS004G007082P00LogH6_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 6 0 = q11EdgeS004G007082P00LogH6 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P00LogH5_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 5 1 = q11EdgeS004G007082P00LogH5 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1264390159656397891170769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH6)) = q11EdgeS004G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 5 0 q11EdgeS004G007082P00LogH6 q11EdgeS004G007082P00LogH5 q11EdgeS004G007082P00LogH6_exact hBridge32
theorem q11EdgeS004G007082P00LogH4_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 4 2 = q11EdgeS004G007082P00LogH4 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH4 = N3.frac (13913889528411860755211348) (125174625805983391225906131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13908291756220376802878459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (1 : Int) * (13908291756220376802878459 : Int) = (621974687942661370321 : Int) * 1264390159656397891170769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH5) = N3.frac (621974687942661370321) (13908291756220376802878459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13908291756220376802878459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125174625805983391225906131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13908291756220376802878459 + (621974687942661370321 : Int) * 9) * (125174625805983391225906131 : Int) = (13913889528411860755211348 : Int) * 9 * 13908291756220376802878459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH5)) = N3.frac (13913889528411860755211348) (125174625805983391225906131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125174625805983391225906131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125174625805983391225906131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13913889528411860755211348 : Int) * 125174625805983391225906131 = (13913889528411860755211348 : Int) * 125174625805983391225906131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH5)) = q11EdgeS004G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 4 1 q11EdgeS004G007082P00LogH5 q11EdgeS004G007082P00LogH4 q11EdgeS004G007082P00LogH5_exact hBridge32
theorem q11EdgeS004G007082P00LogH3_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 3 3 = q11EdgeS004G007082P00LogH3 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH3 = N3.frac (158330143717439722006707882042534171019360032303695) (1107886955754300425134341937250976469820385395593173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH4 = N3.frac (13913889528411860755211348) (125174625805983391225906131) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125174625805983391225906131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158269565107757203590620276750139495688626485084739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (13913889528411860755211348 : Int) * (158269565107757203590620276750139495688626485084739 : Int) = (8654087097502630869657898913525047247649602708 : Int) * 1264390159656397891170769 * 125174625805983391225906131 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH4) = N3.frac (8654087097502630869657898913525047247649602708) (158269565107757203590620276750139495688626485084739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158269565107757203590620276750139495688626485084739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1107886955754300425134341937250976469820385395593173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158269565107757203590620276750139495688626485084739 + (8654087097502630869657898913525047247649602708 : Int) * 7) * (1107886955754300425134341937250976469820385395593173 : Int) = (158330143717439722006707882042534171019360032303695 : Int) * 7 * 158269565107757203590620276750139495688626485084739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH4)) = N3.frac (158330143717439722006707882042534171019360032303695) (1107886955754300425134341937250976469820385395593173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1107886955754300425134341937250976469820385395593173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1107886955754300425134341937250976469820385395593173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158330143717439722006707882042534171019360032303695 : Int) * 1107886955754300425134341937250976469820385395593173 = (158330143717439722006707882042534171019360032303695 : Int) * 1107886955754300425134341937250976469820385395593173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH4)) = q11EdgeS004G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 3 2 q11EdgeS004G007082P00LogH4 q11EdgeS004G007082P00LogH3 q11EdgeS004G007082P00LogH4_exact hBridge32
theorem q11EdgeS004G007082P00LogH2_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 2 4 = q11EdgeS004G007082P00LogH2 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH2 = N3.frac (1401293751576073397370985517907953723484351211623932923434025469593851740512) (7004006824337102704410520295934608650828087612692340160169119224090967800185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH3 = N3.frac (158330143717439722006707882042534171019360032303695) (1107886955754300425134341937250976469820385395593173) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1107886955754300425134341937250976469820385395593173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1400801364867420540882104059186921730165617522538468032033823844818193560037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (158330143717439722006707882042534171019360032303695 : Int) * (1400801364867420540882104059186921730165617522538468032033823844818193560037 : Int) = (98477341730571297776291744206398663746737817092978280040324955131636095 : Int) * 1264390159656397891170769 * 1107886955754300425134341937250976469820385395593173 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH3) = N3.frac (98477341730571297776291744206398663746737817092978280040324955131636095) (1400801364867420540882104059186921730165617522538468032033823844818193560037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1400801364867420540882104059186921730165617522538468032033823844818193560037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7004006824337102704410520295934608650828087612692340160169119224090967800185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1400801364867420540882104059186921730165617522538468032033823844818193560037 + (98477341730571297776291744206398663746737817092978280040324955131636095 : Int) * 5) * (7004006824337102704410520295934608650828087612692340160169119224090967800185 : Int) = (1401293751576073397370985517907953723484351211623932923434025469593851740512 : Int) * 5 * 1400801364867420540882104059186921730165617522538468032033823844818193560037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH3)) = N3.frac (1401293751576073397370985517907953723484351211623932923434025469593851740512) (7004006824337102704410520295934608650828087612692340160169119224090967800185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7004006824337102704410520295934608650828087612692340160169119224090967800185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7004006824337102704410520295934608650828087612692340160169119224090967800185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1401293751576073397370985517907953723484351211623932923434025469593851740512 : Int) * 7004006824337102704410520295934608650828087612692340160169119224090967800185 = (1401293751576073397370985517907953723484351211623932923434025469593851740512 : Int) * 7004006824337102704410520295934608650828087612692340160169119224090967800185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH3)) = q11EdgeS004G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 2 3 q11EdgeS004G007082P00LogH3 q11EdgeS004G007082P00LogH2 q11EdgeS004G007082P00LogH3_exact hBridge32
theorem q11EdgeS004G007082P00LogH1_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 1 5 = q11EdgeS004G007082P00LogH1 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH1 = N3.frac (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107) (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH2 = N3.frac (1401293751576073397370985517907953723484351211623932923434025469593851740512) (7004006824337102704410520295934608650828087612692340160169119224090967800185) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7004006824337102704410520295934608650828087612692340160169119224090967800185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (1401293751576073397370985517907953723484351211623932923434025469593851740512 : Int) * (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) = (871569243852529496101801642624539579092021436372679273710926229924369975633912220771552830144352 : Int) * 1264390159656397891170769 * 7004006824337102704410520295934608650828087612692340160169119224090967800185 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH2) = N3.frac (871569243852529496101801642624539579092021436372679273710926229924369975633912220771552830144352) (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 + (871569243852529496101801642624539579092021436372679273710926229924369975633912220771552830144352 : Int) * 3) * (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) = (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107 : Int) * 3 * 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH2)) = N3.frac (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107) (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107 : Int) * 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 = (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107 : Int) * 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH2)) = q11EdgeS004G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 1 4 q11EdgeS004G007082P00LogH2 q11EdgeS004G007082P00LogH1 q11EdgeS004G007082P00LogH2_exact hBridge32
theorem q11EdgeS004G007082P00LogH0_exact : hsum (q11EdgeS004G007082P00LogY ^ 2) 0 6 = q11EdgeS004G007082P00LogH0 := by
  have hBridge1 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt2 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge6 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge8 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P00LogH0 = N3.frac (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132) (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P00LogH1 = N3.frac (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107) (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265) := rfl
  have hInt19 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (621974687942661370321 : Int) * (2952804004863215751919267364262681705518076791772495242749063169283192938699827364348816182865075107 : Int) * (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) = (1836569349480639364627151677027485398928465385730589559586605328265427368703921162803900119521228657681548729217205699347 : Int) * 1264390159656397891170769 * 8855797306858089667269496687860171497816954311008367690426056729159805706172580356384133890104792265 := rfl
  have hBridge23 : ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH1) = N3.frac (1836569349480639364627151677027485398928465385730589559586605328265427368703921162803900119521228657681548729217205699347) (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 + (1836569349480639364627151677027485398928465385730589559586605328265427368703921162803900119521228657681548729217205699347 : Int) * 1) * (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) = (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132 : Int) * 1 * 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH1)) = N3.frac (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132) (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132 : Int) * 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 = (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132 : Int) * 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P00LogY ^ 2) * q11EdgeS004G007082P00LogH1)) = q11EdgeS004G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 0 5 q11EdgeS004G007082P00LogH1 q11EdgeS004G007082P00LogH0 q11EdgeS004G007082P00LogH1_exact hBridge32
theorem q11EdgeS004G007082P00LogP0_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P00LogP0 := by
  have hBridge1 : q11EdgeS004G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P00LogP1_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P00LogP1 := by
  have hBridge1 : q11EdgeS004G007082P00LogP1 = N3.frac (621974687942661370321) (1264390159656397891170769) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (621974687942661370321 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP0 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (621974687942661370321 : Int) * 1264390159656397891170769 = (621974687942661370321 : Int) * 1264390159656397891170769 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP0 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 0 q11EdgeS004G007082P00LogP0 q11EdgeS004G007082P00LogP1 q11EdgeS004G007082P00LogP0_exact hBridge19
theorem q11EdgeS004G007082P00LogP2_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P00LogP2 := by
  have hBridge1 : q11EdgeS004G007082P00LogP2 = N3.frac (386852512441370991393400588149465499643041) (1598682475835931349400204815657974703925520051361) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP1 = N3.frac (621974687942661370321) (1264390159656397891170769) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1598682475835931349400204815657974703925520051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (621974687942661370321 : Int) * (621974687942661370321 : Int) * (1598682475835931349400204815657974703925520051361 : Int) = (386852512441370991393400588149465499643041 : Int) * 1264390159656397891170769 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP1 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (386852512441370991393400588149465499643041) (1598682475835931349400204815657974703925520051361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1598682475835931349400204815657974703925520051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1598682475835931349400204815657974703925520051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386852512441370991393400588149465499643041 : Int) * 1598682475835931349400204815657974703925520051361 = (386852512441370991393400588149465499643041 : Int) * 1598682475835931349400204815657974703925520051361 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP1 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 1 q11EdgeS004G007082P00LogP1 q11EdgeS004G007082P00LogP2 q11EdgeS004G007082P00LogP1_exact hBridge19
theorem q11EdgeS004G007082P00LogP3_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P00LogP3 := by
  have hBridge1 : q11EdgeS004G007082P00LogP3 = N3.frac (240612470705556247712894504598721008978841539160388965411586161) (2021358390862078702571578728985457042086028171051180421405229213301866609) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP2 = N3.frac (386852512441370991393400588149465499643041) (1598682475835931349400204815657974703925520051361) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (1598682475835931349400204815657974703925520051361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2021358390862078702571578728985457042086028171051180421405229213301866609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386852512441370991393400588149465499643041 : Int) * (621974687942661370321 : Int) * (2021358390862078702571578728985457042086028171051180421405229213301866609 : Int) = (240612470705556247712894504598721008978841539160388965411586161 : Int) * 1598682475835931349400204815657974703925520051361 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP2 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (240612470705556247712894504598721008978841539160388965411586161) (2021358390862078702571578728985457042086028171051180421405229213301866609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2021358390862078702571578728985457042086028171051180421405229213301866609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2021358390862078702571578728985457042086028171051180421405229213301866609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240612470705556247712894504598721008978841539160388965411586161 : Int) * 2021358390862078702571578728985457042086028171051180421405229213301866609 = (240612470705556247712894504598721008978841539160388965411586161 : Int) * 2021358390862078702571578728985457042086028171051180421405229213301866609 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP2 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 2 q11EdgeS004G007082P00LogP2 q11EdgeS004G007082P00LogP3 q11EdgeS004G007082P00LogP2_exact hBridge19
theorem q11EdgeS004G007082P00LogP4_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P00LogP4 := by
  have hBridge1 : q11EdgeS004G007082P00LogP4 = N3.frac (149654866382201097683743147539389616046279938489847679760174174599759889298419727681) (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP3 = N3.frac (240612470705556247712894504598721008978841539160388965411586161) (2021358390862078702571578728985457042086028171051180421405229213301866609) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (2021358390862078702571578728985457042086028171051180421405229213301866609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240612470705556247712894504598721008978841539160388965411586161 : Int) * (621974687942661370321 : Int) * (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 : Int) = (149654866382201097683743147539389616046279938489847679760174174599759889298419727681 : Int) * 2021358390862078702571578728985457042086028171051180421405229213301866609 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP3 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (149654866382201097683743147539389616046279938489847679760174174599759889298419727681) (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149654866382201097683743147539389616046279938489847679760174174599759889298419727681 : Int) * 2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 = (149654866382201097683743147539389616046279938489847679760174174599759889298419727681 : Int) * 2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP3 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 3 q11EdgeS004G007082P00LogP3 q11EdgeS004G007082P00LogP4 q11EdgeS004G007082P00LogP3_exact hBridge19
theorem q11EdgeS004G007082P00LogP5_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P00LogP5 := by
  have hBridge1 : q11EdgeS004G007082P00LogP5 = N3.frac (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601) (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP4 = N3.frac (149654866382201097683743147539389616046279938489847679760174174599759889298419727681) (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149654866382201097683743147539389616046279938489847679760174174599759889298419727681 : Int) * (621974687942661370321 : Int) * (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 : Int) = (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601 : Int) * 2555785658544903222877199621316066810336783350940365855822815794851314778116184807037268077952321 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP4 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601) (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601 : Int) * 3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 = (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601 : Int) * 3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP4 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 4 q11EdgeS004G007082P00LogP4 q11EdgeS004G007082P00LogP5 q11EdgeS004G007082P00LogP4_exact hBridge19
theorem q11EdgeS004G007082P00LogP6_exact : (q11EdgeS004G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P00LogP6 := by
  have hBridge1 : q11EdgeS004G007082P00LogP6 = N3.frac (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921) (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881) := rfl
  have hBridge2 : q11EdgeS004G007082P00LogP5 = N3.frac (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601) (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849) := rfl
  have hBridge3 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hInt4 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge8 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge10 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge9.trans hBridge8
  have hInt11 : (3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93081538817170211521954411645954371155509837042706560267721972461457171491384028682634814642591115555601 : Int) * (621974687942661370321 : Int) * (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 : Int) = (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921 : Int) * 3231510236855122211166684432090312865461729745496726988377552309267006967916270738046796537657387031691513335358850904849 * 1264390159656397891170769 := rfl
  have hBridge15 : (q11EdgeS004G007082P00LogP5 * (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921) (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921 : Int) * 4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 = (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921 : Int) * 4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 := rfl
  have hBridge19 : (q11EdgeS004G007082P00LogP5 * (q11EdgeS004G007082P00LogY ^ 2)) = q11EdgeS004G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00LogY ^ 2) 5 q11EdgeS004G007082P00LogP5 q11EdgeS004G007082P00LogP6 q11EdgeS004G007082P00LogP5_exact hBridge19
def q11EdgeS004G007082P00LogPositive : QI := ⟨((786513668705 : Rat) / 549755813888), ((393256834353 : Rat) / 274877906944)⟩
theorem q11EdgeS004G007082P00LogPositive_exact : logPos q11EdgeS004G007082P00LogArgument q11EdgeS004G007082P00LogK = q11EdgeS004G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P00LogArgument q11EdgeS004G007082P00LogK q11EdgeS004G007082P00LogDown q11EdgeS004G007082P00LogUp q11EdgeS004G007082P00LogY q11EdgeS004G007082P00LogH0 q11EdgeS004G007082P00LogP6 q11EdgeS004G007082P00LogPositive
    q11EdgeS004G007082P00LogDown_exact q11EdgeS004G007082P00LogUp_exact q11EdgeS004G007082P00LogY_exact q11EdgeS004G007082P00LogH0_exact q11EdgeS004G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00LogDown = N3.frac (574695234249) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082P00LogUp = N3.frac (1149390468499) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P00LogY = N3.frac (24939420361) (1124451048137) := rfl
  have hBridge7 : q11EdgeS004G007082P00LogH0 = N3.frac (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132) (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785) := rfl
  have hBridge8 : q11EdgeS004G007082P00LogP6 = N3.frac (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921) (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (574695234249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574695234248 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1124451048137 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124451048136 rfl
  have hInt15 : (0 : Int) * 1124451048137 ≤ (24939420361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24939420361 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24939420361 : Int) * (11199019540052479101057188708869961564223822033531889604287805356938444571198582028494953903102367293468775255747635591001132 : Int) * (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) = (279297055940421652301432628711410820736090996384305632339979525822835517162619830815775735556787599946035635930925565335821899774848652 : Int) * 1124451048137 * 11197182970702998461692561557192934078824893568146159014728218751610179143829878107332150002982846064811093707018418385301785 := rfl
  have hBridge21 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0) = N3.frac (279297055940421652301432628711410820736090996384305632339979525822835517162619830815775735556787599946035635930925565335821899774848652) (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (279297055940421652301432628711410820736090996384305632339979525822835517162619830815775735556787599946035635930925565335821899774848652 : Int) * (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) = (558594111880843304602865257422821641472181992768611264679959051645671034325239661631551471113575199892071271861851130671643799549697304 : Int) * 1 * 12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) = N3.frac (558594111880843304602865257422821641472181992768611264679959051645671034325239661631551471113575199892071271861851130671643799549697304) (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4594383005559947892110099781237358821933461509639109530798507116075704931970690157814904435594191145250630343512301613266421557884104736504295008156152054697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24939420361 : Int) * (57894361059032163470072413888548593473996727829351157631436182325404610987817147071201574895454728754482539911629897926717921 : Int) * (4594383005559947892110099781237358821933461509639109530798507116075704931970690157814904435594191145250630343512301613266421557884104736504295008156152054697 : Int) = (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 1124451048137 * 4085889744308532137309930168188076061886239701526512954692336985827465532241050817089798713632297420814894911157271659582174483883220883629158881 := rfl
  have hBridge31 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) = N3.frac (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481) (4594383005559947892110099781237358821933461509639109530798507116075704931970690157814904435594191145250630343512301613266421557884104736504295008156152054697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1124451048137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24939420361 : Int) * (24939420361 : Int) * (1264390159656397891170769 : Int) = (621974687942661370321 : Int) * 1124451048137 * 1124451048137 := rfl
  have hBridge36 : (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) = N3.frac (621974687942661370321) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082P00LogY ^ 2) = (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogY) := pow_two q11EdgeS004G007082P00LogY
  have hBridge38 : (q11EdgeS004G007082P00LogY ^ 2) = N3.frac (621974687942661370321) (1264390159656397891170769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1264390159656397891170769 - (621974687942661370321 : Int) * 1) * (1264390159656397891170769 : Int) = (1263768184968455229800448 : Int) * 1 * 1264390159656397891170769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2)) = N3.frac (1263768184968455229800448) (1264390159656397891170769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4594383005559947892110099781237358821933461509639109530798507116075704931970690157814904435594191145250630343512301613266421557884104736504295008156152054697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1264390159656397891170769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4592122951640397636734371943357265914697204348839391947001395692835484577534658935540233222940831280118827260721029478375514831369226854732432301293488308224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1263768184968455229800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 1264390159656397891170769 * (4592122951640397636734371943357265914697204348839391947001395692835484577534658935540233222940831280118827260721029478375514831369226854732432301293488308224 : Int) = (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 4594383005559947892110099781237358821933461509639109530798507116075704931970690157814904435594191145250630343512301613266421557884104736504295008156152054697 * (1263768184968455229800448 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))) = N3.frac (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481) (4592122951640397636734371943357265914697204348839391947001395692835484577534658935540233222940831280118827260721029478375514831369226854732432301293488308224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4592122951640397636734371943357265914697204348839391947001395692835484577534658935540233222940831280118827260721029478375514831369226854732432301293488308224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * (2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 : Int) = (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 1 * 4592122951640397636734371943357265914697204348839391947001395692835484577534658935540233222940831280118827260721029478375514831369226854732432301293488308224 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2)))) = N3.frac (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481) (2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G007082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G007082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1149390468499 : Int) * 549755813888 - (574695234249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149390468498 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (574695234249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1149390468498 : Int) = (1 : Int) * 1099511627776 * (574695234249 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) / q11EdgeS004G007082P00LogDown) = N3.frac (1) (1149390468498) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((558594111880843304602865257422821641472181992768611264679959051645671034325239661631551471113575199892071271861851130671643799549697304 : Int) * 2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 - (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545) * (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) = (117655577817619926070542539581103919741593603900824929116112763560268826451083661452117359587755976499438675636485769985463625731691067549467997182677361081477 : Int) * 12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 * 2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) = N3.frac (117655577817619926070542539581103919741593603900824929116112763560268826451083661452117359587755976499438675636485769985463625731691067549467997182677361081477) (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((117655577817619926070542539581103919741593603900824929116112763560268826451083661452117359587755976499438675636485769985463625731691067549467997182677361081477 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) * (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Int) = (361827879087683655076662128422994189671600220861957042870858678353707767843863024186728759390996400389343890646937610545437528276646247131407896933096083618392069062910296949 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogK : Rat) * L2.lo)) = N3.frac (361827879087683655076662128422994189671600220861957042870858678353707767843863024186728759390996400389343890646937610545437528276646247131407896933096083618392069062910296949) (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((558594111880843304602865257422821641472181992768611264679959051645671034325239661631551471113575199892071271861851130671643799549697304 : Int) * 2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 + (1443851806982712260599404373076487976823305718074695594052360059158304082832851280612456073682970108653274025891097817049940604890989481 : Int) * 12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545) * (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) = (117655577817619926073877837255233985063578228002631616342574599769021373273344613188773042019099862957653449166693430936452688731499503506853359979975546782587 : Int) * 12590684127588753983978899486041987596464998149989418340121816795439083594717843714206585855651768934008160151762185346516583258307024545 * 2296061475820198818367185971678632957348602174419695973500697846417742288767329467770116611470415640059413630360514739187757415684613427366216150646744154112 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) = N3.frac (117655577817619926073877837255233985063578228002631616342574599769021373273344613188773042019099862957653449166693430936452688731499503506853359979975546782587) (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149390468498 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((117655577817619926073877837255233985063578228002631616342574599769021373273344613188773042019099862957653449166693430936452688731499503506853359979975546782587 : Int) * 1149390468498 + (1 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) * (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) = (117655577819927193340534263482373359196767413931576888332458548761741834405825226991419367655373205116067978205034287685207845332364747351806524385216902742907 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 * 1149390468498 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) / q11EdgeS004G007082P00LogDown)) = N3.frac (117655577819927193340534263482373359196767413931576888332458548761741834405825226991419367655373205116067978205034287685207845332364747351806524385216902742907) (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((117655577819927193340534263482373359196767413931576888332458548761741834405825226991419367655373205116067978205034287685207845332364747351806524385216902742907 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360) * (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Int) = (361827879087903693230815535129843678762100290444450786895881285796981551113128025251461024172439973357557760880573053072090957793133985631036178224368342250922849789151788171 : Int) * 2651951004572329635214099797288821065737635511454748849393306012612492343526265535274484686248330064268622743066394523761859815115728508607979653996989497999360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) / q11EdgeS004G007082P00LogDown)) + ((q11EdgeS004G007082P00LogK : Rat) * L2.hi)) = N3.frac (361827879087903693230815535129843678762100290444450786895881285796981551113128025251461024172439973357557760880573053072090957793133985631036178224368342250922849789151788171) (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1573027337410 : Int) * 252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 ≤ (361827879087683655076662128422994189671600220861957042870858678353707767843863024186728759390996400389343890646937610545437528276646247131407896933096083618392069062910296949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55217323198130976918770186558846444519046339924130475401573407383308204424768973493492754548768928229612303932700987626137980930037119285522040203858107129111546266516455424 rfl
  have hInt114 : (361827879087683655076662128422994189671600220861957042870858678353707767843863024186728759390996400389343890646937610545437528276646247131407896933096083618392069062910296949 : Int) * 1099511627776 < ((1573027337410 : Int)+1) * 252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197692432944707466380914318645241868177185074055852744640970577278985453214378359200988588362792090167587588403800565314408037204626320332395941325090628870888453733483544575 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogK : Rat) * L2.lo))) = N3.frac (1573027337410) 1099511627776 := root129_rdn_cert (1573027337410 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1573027337412 : Int)-1) * 252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 < (361827879087903693230815535129843678762100290444450786895881285796981551113128025251461024172439973357557760880573053072090957793133985631036178224368342250922849789151788171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44242076101331157082923079884443416311776132233428440512840447536410778575767236271071205011472277717751250243005988171909950866689213159572329720895913863020998237351837695 rfl
  have hInt118 : (361827879087903693230815535129843678762100290444450786895881285796981551113128025251461024172439973357557760880573053072090957793133985631036178224368342250922849789151788171 : Int) * 1099511627776 ≤ (1573027337412 : Int) * 252909756142838443299684505204088312696231413979983220042543984662293657639147332694481342911561018397199892336501552940546018134663439617917981528948736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208667680041507286216761425319644896384455281746554779529703537125882879063380096423410137900088740679448642093495564768636067267974226458345651808052822136979001762648162304 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) / q11EdgeS004G007082P00LogDown)) + ((q11EdgeS004G007082P00LogK : Rat) * L2.hi))) = N3.frac (1573027337412) 1099511627776 := root129_rup_cert (1573027337412 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082P00LogPositive.lo = N3.frac (786513668705) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G007082P00LogPositive.hi = N3.frac (393256834353) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1573027337410 : Int) * 549755813888 = (786513668705 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogK : Rat) * L2.lo))) = q11EdgeS004G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1573027337412 : Int) * 274877906944 = (393256834353 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P00LogY * q11EdgeS004G007082P00LogP6) / ((1 : Rat) - (q11EdgeS004G007082P00LogY ^ 2))))) + ((q11EdgeS004G007082P00LogUp - q11EdgeS004G007082P00LogDown) / q11EdgeS004G007082P00LogDown)) + ((q11EdgeS004G007082P00LogK : Rat) * L2.hi))) = q11EdgeS004G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082P00LogValue : QI := ⟨((786513668705 : Rat) / 549755813888), ((393256834353 : Rat) / 274877906944)⟩
theorem q11EdgeS004G007082P00LogValue_exact : logI q11EdgeS004G007082P00LogArgument = q11EdgeS004G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P00LogArgument q11EdgeS004G007082P00LogK q11EdgeS004G007082P00LogPositive q11EdgeS004G007082P00LogValue q11EdgeS004G007082P00LogK_exact q11EdgeS004G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00LogArgument = N3.frac (198719511750539598308856752289349809653281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (198719511750539598308856752289349809653281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198719511750539598308856752289349809653280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P00LogPositive.lo = N3.frac (786513668705) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G007082P00LogPositive.hi = N3.frac (393256834353) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G007082P00LogValue.lo = N3.frac (786513668705) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G007082P00LogValue.hi = N3.frac (393256834353) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (786513668705 : Int) * 549755813888 = (786513668705 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G007082P00LogPositive.lo = q11EdgeS004G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393256834353 : Int) * 274877906944 = (393256834353 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G007082P00LogPositive.hi = q11EdgeS004G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P00AtanMagnitude : Rat := ((1851862110443760579 : Rat) / 599999030000000000)
def q11EdgeS004G007082P00AtanReduced : Rat := ((599999030000000000 : Rat) / 1851862110443760579)
def q11EdgeS004G007082P00AtanRatio : Rat := ((548134009556239421 : Rat) / 8007447471775042316)
def q11EdgeS004G007082P00AtanDown : Rat := ((75264897985 : Rat) / 1099511627776)
def q11EdgeS004G007082P00AtanUp : Rat := ((37632448993 : Rat) / 549755813888)
def q11EdgeS004G007082P00AtanIndex : Nat := 1
theorem q11EdgeS004G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P00AtanArgument = q11EdgeS004G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P00AtanArgument = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (599999030000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599999029999999999 rfl
  have hInt5 : (0 : Int) * 599999030000000000 ≤ (1851862110443760579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851862110443760579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P00AtanMagnitude = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hInt8 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1851862110443760579 : Int) * 599999030000000000 = (1851862110443760579 : Int) * 599999030000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P00AtanArgument = q11EdgeS004G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P00AtanMagnitude = q11EdgeS004G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P00AtanMagnitude = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (599999030000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599999029999999999 rfl
  have hInt5 : (1 : Int) * 599999030000000000 < (1851862110443760579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251863080443760578 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (599999030000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 599999030000000000 * (1851862110443760579 : Int) = (599999030000000000 : Int) * 1 * (1851862110443760579 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P00AtanMagnitude) = N3.frac (599999030000000000) (1851862110443760579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P00AtanReduced = N3.frac (599999030000000000) (1851862110443760579) := rfl
  have hInt14 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (599999030000000000 : Int) * 1851862110443760579 = (599999030000000000 : Int) * 1851862110443760579 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P00AtanMagnitude) = q11EdgeS004G007082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P00AtanIndex_exact : atIdx q11EdgeS004G007082P00AtanReduced = q11EdgeS004G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P00AtanReduced = N3.frac (599999030000000000) (1851862110443760579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1851862110443760579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851862110443760578 rfl
  have hInt12 : (1 : Int) * 1851862110443760579 ≤ (599999030000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2948130129556239421 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1851862110443760579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851862110443760578 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (599999030000000000 : Int) * 8 < (3 : Int) * 1851862110443760579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755594091331281736 rfl
  have hBridge25 : q11EdgeS004G007082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082P00AtanIndex]
theorem q11EdgeS004G007082P00AtanRatio_exact : (q11EdgeS004G007082P00AtanReduced - (q11EdgeS004G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P00AtanReduced * ((q11EdgeS004G007082P00AtanIndex : Rat) / 4)) = q11EdgeS004G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P00AtanReduced = N3.frac (599999030000000000) (1851862110443760579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7407448441775042316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((599999030000000000 : Int) * 4 - (1 : Int) * 1851862110443760579) * (7407448441775042316 : Int) = (548134009556239421 : Int) * 1851862110443760579 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082P00AtanReduced - ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (548134009556239421) (7407448441775042316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (599999030000000000 : Int) * (1 : Int) * (1851862110443760579 : Int) = (149999757500000000 : Int) * 1851862110443760579 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082P00AtanReduced * ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (149999757500000000) (1851862110443760579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1851862110443760579 + (149999757500000000 : Int) * 1) * (1851862110443760579 : Int) = (2001861867943760579 : Int) * 1 * 1851862110443760579 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P00AtanReduced * ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2001861867943760579) (1851862110443760579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7407448441775042316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1851862110443760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8007447471775042316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2001861867943760579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (548134009556239421 : Int) * 1851862110443760579 * (8007447471775042316 : Int) = (548134009556239421 : Int) * 7407448441775042316 * (2001861867943760579 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P00AtanReduced - ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P00AtanReduced * ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (548134009556239421) (8007447471775042316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P00AtanRatio = N3.frac (548134009556239421) (8007447471775042316) := rfl
  have hInt35 : (8007447471775042316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8007447471775042316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (548134009556239421 : Int) * 8007447471775042316 = (548134009556239421 : Int) * 8007447471775042316 := rfl
  have hBridge38 : ((q11EdgeS004G007082P00AtanReduced - ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P00AtanReduced * ((q11EdgeS004G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P00AtanDown_exact : rdn q11EdgeS004G007082P00AtanRatio = q11EdgeS004G007082P00AtanDown := by
  have hBridge1 : q11EdgeS004G007082P00AtanRatio = N3.frac (548134009556239421) (8007447471775042316) := rfl
  have hInt2 : 0 < (8007447471775042316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75264897985 : Int) * 8007447471775042316 ≤ (548134009556239421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171618418091624436 rfl
  have hInt4 : (548134009556239421 : Int) * 1099511627776 < ((75264897985 : Int)+1) * 8007447471775042316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4835829053683417879 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P00AtanRatio) = N3.frac (75264897985) 1099511627776 := root129_rdn_cert (75264897985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75264897985 : Int) * 1099511627776 = (75264897985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P00AtanRatio) = q11EdgeS004G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P00AtanUp_exact : rup q11EdgeS004G007082P00AtanRatio = q11EdgeS004G007082P00AtanUp := by
  have hBridge1 : q11EdgeS004G007082P00AtanRatio = N3.frac (548134009556239421) (8007447471775042316) := rfl
  have hInt2 : 0 < (8007447471775042316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75264897986 : Int)-1) * 8007447471775042316 < (548134009556239421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171618418091624435 rfl
  have hInt4 : (548134009556239421 : Int) * 1099511627776 ≤ (75264897986 : Int) * 8007447471775042316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4835829053683417880 rfl
  have hBridge5 : (rup q11EdgeS004G007082P00AtanRatio) = N3.frac (75264897986) 1099511627776 := root129_rup_cert (75264897986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P00AtanUp = N3.frac (37632448993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75264897986 : Int) * 549755813888 = (37632448993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P00AtanRatio) = q11EdgeS004G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P00AtanH0 : Rat := ((1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G007082P00AtanH1 : Rat := ((492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G007082P00AtanH2 : Rat := ((1220341729304128096579142486701666897626601314234218667395232701774015405893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G007082P00AtanH3 : Rat := ((144163362443753256968600619130695992848036194324799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G007082P00AtanH4 : Rat := ((13247200771942688808225911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P00AtanP1 : Rat := ((5664804868692457060225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082P00AtanP2 : Rat := ((32090014200361765675766595130855449277050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082P00AtanP3 : Rat := ((181783668678619414456918930120386693056533424778250577345998890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082P00AtanP4 : Rat := ((1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082P00AtanP5 : Rat := ((5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082P00AtanP6 : Rat := ((33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082P00AtanH6_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 6 0 = q11EdgeS004G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P00AtanH5_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 5 1 = q11EdgeS004G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5664804868692457060225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH6)) = q11EdgeS004G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 5 0 q11EdgeS004G007082P00AtanH6 q11EdgeS004G007082P00AtanH5 q11EdgeS004G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a726caac79b4cc4 : q11EdgeS004G007082P00AtanH4 = N3.frac (13247200771942688808225911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanH4_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 4 2 = q11EdgeS004G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH4 = N3.frac (13247200771942688808225911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a726caac79b4cc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5664804868692457060225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5664804868692457060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH5) = N3.frac (-5664804868692457060225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5664804868692457060225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247200771942688808225911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH5)) = N3.frac (13247200771942688808225911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247200771942688808225911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247200771942688808225911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH5)) = q11EdgeS004G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 4 1 q11EdgeS004G007082P00AtanH5 q11EdgeS004G007082P00AtanH4 q11EdgeS004G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d8f05421609d4bf : q11EdgeS004G007082P00AtanH3 = N3.frac (144163362443753256968600619130695992848036194324799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanH3_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 3 3 = q11EdgeS004G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH3 = N3.frac (144163362443753256968600619130695992848036194324799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8f05421609d4bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH4 = N3.frac (13247200771942688808225911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a726caac79b4cc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5664804868692457060225 : Int) * (13247200771942688808225911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75042807429447419080597044030860871128732489975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH4) = N3.frac (-75042807429447419080597044030860871128732489975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75042807429447419080597044030860871128732489975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144163362443753256968600619130695992848036194324799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH4)) = N3.frac (144163362443753256968600619130695992848036194324799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144163362443753256968600619130695992848036194324799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144163362443753256968600619130695992848036194324799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH4)) = q11EdgeS004G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 3 2 q11EdgeS004G007082P00AtanH4 q11EdgeS004G007082P00AtanH3 q11EdgeS004G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c55f359bba6fa747 : q11EdgeS004G007082P00AtanH2 = N3.frac (1220341729304128096579142486701666897626601314234218667395232701774015405893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanH2_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 2 4 = q11EdgeS004G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH2 = N3.frac (1220341729304128096579142486701666897626601314234218667395232701774015405893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c55f359bba6fa747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH3 = N3.frac (144163362443753256968600619130695992848036194324799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8f05421609d4bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5664804868692457060225 : Int) * (144163362443753256968600619130695992848036194324799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-816657317458448764416536262635126768369005260117054116608079144354019775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH3) = N3.frac (-816657317458448764416536262635126768369005260117054116608079144354019775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-816657317458448764416536262635126768369005260117054116608079144354019775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220341729304128096579142486701666897626601314234218667395232701774015405893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH3)) = N3.frac (1220341729304128096579142486701666897626601314234218667395232701774015405893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220341729304128096579142486701666897626601314234218667395232701774015405893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220341729304128096579142486701666897626601314234218667395232701774015405893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH3)) = q11EdgeS004G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 2 3 q11EdgeS004G007082P00AtanH3 q11EdgeS004G007082P00AtanH2 q11EdgeS004G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79edfb2e737042c4 : q11EdgeS004G007082P00AtanH1 = N3.frac (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanH1_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 1 5 = q11EdgeS004G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH1 = N3.frac (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79edfb2e737042c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH2 = N3.frac (1220341729304128096579142486701666897626601314234218667395232701774015405893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c55f359bba6fa747
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5664804868692457060225 : Int) * (1220341729304128096579142486701666897626601314234218667395232701774015405893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1382599553926119468068185956529449158156492237541382395009947118905310920411976227476505384181185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH2) = N3.frac (-1382599553926119468068185956529449158156492237541382395009947118905310920411976227476505384181185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1382599553926119468068185956529449158156492237541382395009947118905310920411976227476505384181185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH2)) = N3.frac (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH2)) = q11EdgeS004G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 1 4 q11EdgeS004G007082P00AtanH2 q11EdgeS004G007082P00AtanH1 q11EdgeS004G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7674c1aa823b657d : q11EdgeS004G007082P00AtanH0 = N3.frac (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanH0_exact : hsum (-q11EdgeS004G007082P00AtanDown ^ 2) 0 6 = q11EdgeS004G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge8 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (-5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P00AtanH0 = N3.frac (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7674c1aa823b657d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P00AtanH1 = N3.frac (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79edfb2e737042c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5664804868692457060225 : Int) * (492030405743804109565181828168637089315068252426845407462756664288027445734915990827827736698167871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2787256238002226609005915931732614520228594956511859598949189073280462384644172670150237554359184260998724700096207030975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH1) = N3.frac (-2787256238002226609005915931732614520228594956511859598949189073280462384644172670150237554359184260998724700096207030975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2787256238002226609005915931732614520228594956511859598949189073280462384644172670150237554359184260998724700096207030975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH1)) = N3.frac (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P00AtanDown ^ 2)) * q11EdgeS004G007082P00AtanH1)) = q11EdgeS004G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P00AtanDown ^ 2) 0 5 q11EdgeS004G007082P00AtanH1 q11EdgeS004G007082P00AtanH0 q11EdgeS004G007082P00AtanH1_exact hBridge33
theorem q11EdgeS004G007082P00AtanP0_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85cd2284a24d98cd : q11EdgeS004G007082P00AtanP1 = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP1_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP1 = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85cd2284a24d98cd
  have hBridge2 : q11EdgeS004G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP0 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5664804868692457060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5664804868692457060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP0 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 0 q11EdgeS004G007082P00AtanP0 q11EdgeS004G007082P00AtanP1 q11EdgeS004G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b9f4dc374e36fd1 : q11EdgeS004G007082P00AtanP2 = N3.frac (32090014200361765675766595130855449277050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP2_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP2 = N3.frac (32090014200361765675766595130855449277050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b9f4dc374e36fd1
  have hBridge2 : q11EdgeS004G007082P00AtanP1 = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85cd2284a24d98cd
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5664804868692457060225 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32090014200361765675766595130855449277050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP1 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (32090014200361765675766595130855449277050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32090014200361765675766595130855449277050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32090014200361765675766595130855449277050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP1 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 1 q11EdgeS004G007082P00AtanP1 q11EdgeS004G007082P00AtanP2 q11EdgeS004G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c902ae2386c7948 : q11EdgeS004G007082P00AtanP3 = N3.frac (181783668678619414456918930120386693056533424778250577345998890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP3_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP3 = N3.frac (181783668678619414456918930120386693056533424778250577345998890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c902ae2386c7948
  have hBridge2 : q11EdgeS004G007082P00AtanP2 = N3.frac (32090014200361765675766595130855449277050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b9f4dc374e36fd1
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32090014200361765675766595130855449277050625 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (181783668678619414456918930120386693056533424778250577345998890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP2 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (181783668678619414456918930120386693056533424778250577345998890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181783668678619414456918930120386693056533424778250577345998890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (181783668678619414456918930120386693056533424778250577345998890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP2 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 2 q11EdgeS004G007082P00AtanP2 q11EdgeS004G007082P00AtanP3 q11EdgeS004G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_423daa1d7a06a095 : q11EdgeS004G007082P00AtanP4 = N3.frac (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP4_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP4 = N3.frac (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_423daa1d7a06a095
  have hBridge2 : q11EdgeS004G007082P00AtanP3 = N3.frac (181783668678619414456918930120386693056533424778250577345998890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c902ae2386c7948
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181783668678619414456918930120386693056533424778250577345998890625 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP3 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP3 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 3 q11EdgeS004G007082P00AtanP3 q11EdgeS004G007082P00AtanP4 q11EdgeS004G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d899451afa30ac73 : q11EdgeS004G007082P00AtanP5 = N3.frac (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP5_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP5 = N3.frac (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d899451afa30ac73
  have hBridge2 : q11EdgeS004G007082P00AtanP4 = N3.frac (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_423daa1d7a06a095
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1029769011379419771344976141673767312131387518702682246124823603242518936968298812890625 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP4 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP4 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 4 q11EdgeS004G007082P00AtanP4 q11EdgeS004G007082P00AtanP5 q11EdgeS004G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_553e2266f532c168 : q11EdgeS004G007082P00AtanP6 = N3.frac (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanP6_exact : (q11EdgeS004G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P00AtanP6 = N3.frac (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_553e2266f532c168
  have hBridge2 : q11EdgeS004G007082P00AtanP5 = N3.frac (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d899451afa30ac73
  have hBridge3 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75264897985 : Int) * (75264897985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5664804868692457060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P00AtanDown ^ 2) = (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanDown) := pow_two q11EdgeS004G007082P00AtanDown
  have hBridge10 : (q11EdgeS004G007082P00AtanDown ^ 2) = N3.frac (5664804868692457060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5833440509290755338061065341629198611047339495500596012656191437263417109418210717758393921556099521962890625 : Int) * (5664804868692457060225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P00AtanP5 * (q11EdgeS004G007082P00AtanDown ^ 2)) = N3.frac (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P00AtanP5 * (q11EdgeS004G007082P00AtanDown ^ 2)) = q11EdgeS004G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P00AtanDown ^ 2) 5 q11EdgeS004G007082P00AtanP5 q11EdgeS004G007082P00AtanP6 q11EdgeS004G007082P00AtanP5_exact hBridge19
def q11EdgeS004G007082P00AtanSeries : QI := ⟨((2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115 : Rat) / (9009 * 2 ^ 520)), ((2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G007082P00AtanShifted : QI := ⟨((4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G007082P00AtanPositive : QI := ⟨((18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G007082P00AtanValue : QI := ⟨((1382604269287 : Rat) / 1099511627776), ((1382604269289 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9200e720183c3443 : q11EdgeS004G007082P00AtanSeries.lo = N3.frac (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a832d8b99bd87a3 : q11EdgeS004G007082P00AtanSeries.hi = N3.frac (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanSeries_exact : atser q11EdgeS004G007082P00AtanRatio = q11EdgeS004G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P00AtanRatio q11EdgeS004G007082P00AtanDown q11EdgeS004G007082P00AtanUp q11EdgeS004G007082P00AtanH0 q11EdgeS004G007082P00AtanP6 q11EdgeS004G007082P00AtanSeries
    q11EdgeS004G007082P00AtanDown_exact q11EdgeS004G007082P00AtanUp_exact q11EdgeS004G007082P00AtanH0_exact q11EdgeS004G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00AtanDown = N3.frac (75264897985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P00AtanUp = N3.frac (37632448993) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082P00AtanH0 = N3.frac (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7674c1aa823b657d
  have hBridge7 : q11EdgeS004G007082P00AtanP6 = N3.frac (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_553e2266f532c168
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75264897985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75264897985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (75264897985 : Int) * (1786711909276225426022546070266354614390257519474140034792697745009388339673026775208193992268776332924082173477017805878593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (134476689580259681875450094288559821829916745181100300564276746401071156252738888492218247964199329398313441536504817901480835440335105 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) = N3.frac (134476689580259681875450094288559821829916745181100300564276746401071156252738888492218247964199329398313441536504817901480835440335105) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75264897985 : Int) * (33045302198258077132506211869690658700795997534788934304758060193808985056039012052333225288391167363846101660247513563730712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) = N3.frac (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat)) = N3.frac (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((134476689580259681875450094288559821829916745181100300564276746401071156252738888492218247964199329398313441536504817901480835440335105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) - ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat))) = N3.frac (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((134476689580259681875450094288559821829916745181100300564276746401071156252738888492218247964199329398313441536504817901480835440335105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2487151298835390420080341363751063540622863392752200628954482300593522588819165750299045682556783416414938218698468238224095901724215087890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2113440448208409209008440723263399984552912745223371384154807531183212989297080555179806739215703276296015596077342277103316421441911813252897720005531498613365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) + ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat))) = N3.frac (2113440448208409209008440723263399984552912745223371384154807531183212989297080555179806739215703276296015596077342277103316421441911813252897720005531498613365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37632448993 : Int) * 1099511627776 - (75264897985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G007082P00AtanUp - q11EdgeS004G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2113440448208409209008440723263399984552912745223371384154807531183212989297080555179806739215703276296015596077342277103316421441911813252897720005531498613365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) + ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P00AtanUp - q11EdgeS004G007082P00AtanDown)) = N3.frac (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082P00AtanSeries.lo = N3.frac (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9200e720183c3443
  have hBridge52 : q11EdgeS004G007082P00AtanSeries.hi = N3.frac (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a832d8b99bd87a3
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) - ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat))) = q11EdgeS004G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanH0) + ((q11EdgeS004G007082P00AtanDown * q11EdgeS004G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P00AtanUp - q11EdgeS004G007082P00AtanDown)) = q11EdgeS004G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8eaec246beee1493 : q11EdgeS004G007082P00AtanShifted.lo = N3.frac (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aee7e9f692723067 : q11EdgeS004G007082P00AtanShifted.hi = N3.frac (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanShifted_exact : atanS q11EdgeS004G007082P00AtanReduced = q11EdgeS004G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P00AtanReduced q11EdgeS004G007082P00AtanRatio q11EdgeS004G007082P00AtanIndex q11EdgeS004G007082P00AtanSeries q11EdgeS004G007082P00AtanShifted
    q11EdgeS004G007082P00AtanIndex_exact q11EdgeS004G007082P00AtanRatio_exact q11EdgeS004G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P00AtanSeries.lo = N3.frac (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9200e720183c3443
  have hBridge9 : q11EdgeS004G007082P00AtanSeries.hi = N3.frac (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a832d8b99bd87a3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2113440448208405761816740537412277753199782586249304080866145176633141258384611932557498635851973361818699572375527125998945305364933634655977930243419682207115 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082P00AtanSeries.lo) = N3.frac (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2113440448236533041698237497275916793996119380471860504822076256281303134346345529174834007687367113978514595245521157925789173707576904065792428167855866808949 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082P00AtanSeries.hi) = N3.frac (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P00AtanShifted.lo = N3.frac (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8eaec246beee1493
  have hBridge21 : q11EdgeS004G007082P00AtanShifted.hi = N3.frac (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee7e9f692723067
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082P00AtanSeries.lo) = q11EdgeS004G007082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082P00AtanSeries.hi) = q11EdgeS004G007082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d3f3c0387e7cbf1 : q11EdgeS004G007082P00AtanPositive.lo = N3.frac (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a590372d34ae44d : q11EdgeS004G007082P00AtanPositive.hi = N3.frac (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P00AtanPositive_exact : atanP q11EdgeS004G007082P00AtanMagnitude = q11EdgeS004G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P00AtanMagnitude q11EdgeS004G007082P00AtanReduced q11EdgeS004G007082P00AtanShifted q11EdgeS004G007082P00AtanPositive
    q11EdgeS004G007082P00AtanReduced_exact q11EdgeS004G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00AtanMagnitude = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (599999030000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599999029999999999 rfl
  have hInt7 : (1 : Int) * 599999030000000000 < (1851862110443760579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251863080443760578 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P00AtanShifted.lo = N3.frac (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8eaec246beee1493
  have hBridge24 : q11EdgeS004G007082P00AtanShifted.hi = N3.frac (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee7e9f692723067
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4619974383781147093631744161403243846137050683603230756428296886173253766209576850978033486405647991603676018162677748393741761280731938163697776211187797329422201042987223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P00AtanShifted.hi) = N3.frac (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4619974383767734961395577244563760726306628883694840379645731091101102146110047433023999667982079630543825724682418293660544391318054401933672041350612296914601778192915003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P00AtanShifted.lo) = N3.frac (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P00AtanPositive.lo = N3.frac (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3f3c0387e7cbf1
  have hBridge46 : q11EdgeS004G007082P00AtanPositive.hi = N3.frac (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a590372d34ae44d
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P00AtanShifted.hi) = q11EdgeS004G007082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P00AtanShifted.lo) = q11EdgeS004G007082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P00AtanValue_exact : atanI q11EdgeS004G007082P00AtanArgument = q11EdgeS004G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P00AtanArgument q11EdgeS004G007082P00AtanMagnitude q11EdgeS004G007082P00AtanPositive q11EdgeS004G007082P00AtanValue
    q11EdgeS004G007082P00AtanMagnitude_exact q11EdgeS004G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00AtanArgument = N3.frac (1851862110443760579) (599999030000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (599999030000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599999029999999999 rfl
  have hInt7 : (0 : Int) * 599999030000000000 ≤ (1851862110443760579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851862110443760579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P00AtanPositive.lo = N3.frac (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3f3c0387e7cbf1
  have hBridge10 : q11EdgeS004G007082P00AtanPositive.hi = N3.frac (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a590372d34ae44d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1382604269287 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1402676904983139587566711574483392761608030183416353479343965985085970754990104502302098864772254580215084488595663790860518935088698913609406515405001129672957197164899991552 rfl
  have hInt13 : (18541398594679349836341224466462154610792382130328695801459485440499363387975124801630572461294239359883000807835175346016487454179000157243405995767427146814062718689158789127 : Int) * 1099511627776 < ((1382604269287 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13342311088285031465907701414876527619551833912984631864883519982503063930914752030169591266109780695671084580056930549000500197022241839399311837121343062327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P00AtanPositive.lo) = N3.frac (1382604269287) 1099511627776 := root129_rdn_cert (1382604269287 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1382604269289 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1404484339711246877190921401825693513884258076382445770281481095015499442642900738619744092627183129900214080582372451539945518972534801310541323920178726813317128443444330495 rfl
  have hInt17 : (18541398594692761968651116323267978585890175995183885780147850556053519934795791649422551453147332003605209551969844977129115669484940665172736826288557350993926733301862729721 : Int) * 1099511627776 ≤ (1382604269289 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13340503653556924176283491587534226867275606020018539573946004872573535243261955793851946038254852145985954988070221888321073613138405951698177028606165465186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G007082P00AtanPositive.hi) = N3.frac (1382604269289) 1099511627776 := root129_rup_cert (1382604269289 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P00AtanValue.lo = N3.frac (1382604269287) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P00AtanValue.hi = N3.frac (1382604269289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1382604269287 : Int) * 1099511627776 = (1382604269287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P00AtanPositive.lo) = q11EdgeS004G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1382604269289 : Int) * 1099511627776 = (1382604269289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P00AtanPositive.hi) = q11EdgeS004G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P00 : EV := ⟨⟨((262543485237 : Rat) / 1099511627776), ((262543485241 : Rat) / 1099511627776)⟩, ⟨((786513668705 : Rat) / 1099511627776), ((393256834353 : Rat) / 549755813888)⟩, ⟨((1382604269287 : Rat) / 1099511627776), ((1382604269289 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P00AtU_exact : edge q11EdgeS004G007082P00U q11EdgeS004G007082Y = q11EdgeS004G007082P00 := by
  refine q11Edge082_exact q11EdgeS004G007082P00U q11EdgeS004G007082Y q11EdgeS004G007082P00LogArgument q11EdgeS004G007082P00AtanArgument q11EdgeS004G007082P00LogValue q11EdgeS004G007082P00AtanValue q11EdgeS004G007082P00
    q11EdgeS004G007082P00LogArgument_exact q11EdgeS004G007082P00AtanArgument_exact q11EdgeS004G007082P00LogValue_exact q11EdgeS004G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P00U = N3.frac (424076423291621172591) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (424076423291621172591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424076423291621172591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P00LogValue.lo = N3.frac (786513668705) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G007082P00LogValue.hi = N3.frac (393256834353) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (786513668705 : Int) * (1099511627776 : Int) = (786513668705 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) = N3.frac (786513668705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (393256834353 : Int) * (549755813888 : Int) = (393256834353 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) = N3.frac (393256834353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P00AtanValue.lo = N3.frac (1382604269287) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P00AtanValue.hi = N3.frac (1382604269289) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((786513668705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-312997959071 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-312997959071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (424076423291621172591 : Int) * (-312997959071 : Int) * (239693470863642989961328721920000 : Int) = (-132735054980406914875874845022961 : Int) * 217999941800047045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-132735054980406914875874845022961) (239693470863642989961328721920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1382604269287 : Int) * (374521048224442171814576128 : Int) = (296827374190855411372953125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.lo) = N3.frac (296827374190855411372953125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-132735054980406914875874845022961 : Int) * 374521048224442171814576128 + (296827374190855411372953125 : Int) * 239693470863642989961328721920000) * (239693470863642989961328721920000 : Int) = (57234464501740548402815154977039 : Int) * 239693470863642989961328721920000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.lo)) = N3.frac (57234464501740548402815154977039) (239693470863642989961328721920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((393256834353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-156498979535 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-156498979535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (424076423291621172591 : Int) * (-156498979535 : Int) * (23969347086364298996132872192000 : Int) = (-13273505497998283845258322385037 : Int) * 217999941800047045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13273505497998283845258322385037) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1382604269289 : Int) * (374521048224442171814576128 : Int) = (296827374191284785678796875 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.hi) = N3.frac (296827374191284785678796875) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13273505497998283845258322385037 : Int) * 374521048224442171814576128 + (296827374191284785678796875 : Int) * 23969347086364298996132872192000) * (23969347086364298996132872192000 : Int) = (5723446450243942438184677614963 : Int) * 23969347086364298996132872192000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.hi)) = N3.frac (5723446450243942438184677614963) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (239693470863642989961328721920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (262543485237 : Int) * 239693470863642989961328721920000 ≤ (57234464501740548402815154977039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102296184651561485338260499595264 rfl
  have hInt80 : (57234464501740548402815154977039 : Int) * 1099511627776 < ((262543485237 : Int)+1) * 239693470863642989961328721920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137397286212081504623068222324735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.lo))) = N3.frac (262543485237) 1099511627776 := root129_rdn_cert (262543485237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23969347086364298996132872192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((262543485241 : Int)-1) * 23969347086364298996132872192000 < (5723446450243942438184677614963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15163803737923595510599057932287 rfl
  have hInt84 : (5723446450243942438184677614963 : Int) * 1099511627776 ≤ (262543485241 : Int) * 23969347086364298996132872192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8805543348440703485533814259712 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.hi))) = N3.frac (262543485241) 1099511627776 := root129_rup_cert (262543485241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P00.g.lo = N3.frac (262543485237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (262543485237 : Int) * 1099511627776 = (262543485237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.lo))) = q11EdgeS004G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P00.g.hi = N3.frac (262543485241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (262543485241 : Int) * 1099511627776 = (262543485241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P00AtanValue.hi))) = q11EdgeS004G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P00.l.lo = N3.frac (786513668705) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786513668705 : Int) * 1099511627776 = (786513668705 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.lo) = q11EdgeS004G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P00.l.hi = N3.frac (393256834353) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (393256834353 : Int) * 549755813888 = (393256834353 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P00LogValue.hi) = q11EdgeS004G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P00.a.lo = N3.frac (1382604269287) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1382604269287 : Int) * 1099511627776 = (1382604269287 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P00AtanValue.lo = q11EdgeS004G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P00.a.hi = N3.frac (1382604269289) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1382604269289 : Int) * 1099511627776 = (1382604269289 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P00AtanValue.hi = q11EdgeS004G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P00_exact : edge (q11EdgeS004G007082X - pinnedEdge 0) q11EdgeS004G007082Y = q11EdgeS004G007082P00 := by
  rw [q11EdgeS004G007082P00U_exact]
  exact q11EdgeS004G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
