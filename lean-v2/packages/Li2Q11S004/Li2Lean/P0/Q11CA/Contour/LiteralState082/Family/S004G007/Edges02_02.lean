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
def q11EdgeS004G007082P02U : Rat := ((369576437841609411341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082P02LogArgument : Rat := ((155465442366418326623354745291744539418281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082P02AtanArgument : Rat := ((369576437841609411341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082P02U_exact : q11EdgeS004G007082X - pinnedEdge 2 = q11EdgeS004G007082P02U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (16 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (369576437841609411341 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 2) = N3.frac (369576437841609411341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P02U = N3.frac (369576437841609411341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (369576437841609411341 : Int) * 217999941800047045000 = (369576437841609411341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 2) = q11EdgeS004G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P02LogArgument_exact : q11EdgeS004G007082P02U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P02LogArgument := by
  have hBridge1 : q11EdgeS004G007082P02U = N3.frac (369576437841609411341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (369576437841609411341 : Int) * (369576437841609411341 : Int) * (47523974624823898854523964213232025000000 : Int) = (136586743407692984886454745291744539418281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082P02U * q11EdgeS004G007082P02U) = N3.frac (136586743407692984886454745291744539418281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02U ^ 2) = (q11EdgeS004G007082P02U * q11EdgeS004G007082P02U) := pow_two q11EdgeS004G007082P02U
  have hBridge8 : (q11EdgeS004G007082P02U ^ 2) = N3.frac (136586743407692984886454745291744539418281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((136586743407692984886454745291744539418281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P02U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P02LogArgument = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 = (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P02U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P02AtanArgument_exact : q11EdgeS004G007082P02U / q11EdgeS004G007082Y = q11EdgeS004G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P02U = N3.frac (369576437841609411341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (369576437841609411341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (369576437841609411341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P02U / q11EdgeS004G007082Y) = N3.frac (369576437841609411341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P02AtanArgument = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369576437841609411341 : Int) * 137399777870000000000 = (369576437841609411341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P02U / q11EdgeS004G007082Y) = q11EdgeS004G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P02LogK : Int := 2
def q11EdgeS004G007082P02LogDown : Rat := ((56200601561 : Rat) / 68719476736)
def q11EdgeS004G007082P02LogUp : Rat := ((899209624977 : Rat) / 1099511627776)
def q11EdgeS004G007082P02LogY : Rat := ((-12518875175 : Rat) / 124920078297)
theorem q11EdgeS004G007082P02LogK_exact : logRed q11EdgeS004G007082P02LogArgument = q11EdgeS004G007082P02LogK := by
  have hBridge1 : q11EdgeS004G007082P02LogArgument = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-141526995895090603630980831365349051879 : Int) * 155465442366418326623354745291744539418281 + (462978048391760799533479330181579580862 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P02LogArgument.num = (155465442366418326623354745291744539418281 : Int) ∧ q11EdgeS004G007082P02LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-141526995895090603630980831365349051879) (462978048391760799533479330181579580862) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 155465442366418326623354745291744539418281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (155465442366418326623354745291744539418281 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 155465442366418326623354745291744539418281 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95047949249647797709047928426464050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155465442366418326623354745291744539418281 : Int) * 1 * (95047949249647797709047928426464050000000 : Int) = (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P02LogArgument / pow2z (1 : Int)) = N3.frac (155465442366418326623354745291744539418281) (95047949249647797709047928426464050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (95047949249647797709047928426464050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95047949249647797709047928426464049999999 rfl
  have hInt41 : (4 : Int) * 95047949249647797709047928426464050000000 < (155465442366418326623354745291744539418281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86204530100663789033872522169377418254842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 155465442366418326623354745291744539418281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G007082P02LogDown_exact : rdn (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK) = q11EdgeS004G007082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogArgument = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155465442366418326623354745291744539418281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK) = N3.frac (155465442366418326623354745291744539418281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899209624976 : Int) * 190095898499295595418095856852928100000000 ≤ (155465442366418326623354745291744539418281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189174188528214288879054162061312841773056 rfl
  have hInt18 : (155465442366418326623354745291744539418281 : Int) * 1099511627776 < ((899209624976 : Int)+1) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921709971081306539041694791615258226943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK)) = N3.frac (899209624976) 1099511627776 := root129_rdn_cert (899209624976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P02LogDown = N3.frac (56200601561) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899209624976 : Int) * 68719476736 = (56200601561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK)) = q11EdgeS004G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P02LogUp_exact : rup (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK) = q11EdgeS004G007082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogArgument = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155465442366418326623354745291744539418281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (155465442366418326623354745291744539418281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK) = N3.frac (155465442366418326623354745291744539418281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899209624977 : Int)-1) * 190095898499295595418095856852928100000000 < (155465442366418326623354745291744539418281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189174188528214288879054162061312841773055 rfl
  have hInt18 : (155465442366418326623354745291744539418281 : Int) * 1099511627776 ≤ (899209624977 : Int) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 921709971081306539041694791615258226944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK)) = N3.frac (899209624977) 1099511627776 := root129_rup_cert (899209624977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P02LogUp = N3.frac (899209624977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899209624977 : Int) * 1099511627776 = (899209624977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P02LogArgument / pow2z q11EdgeS004G007082P02LogK)) = q11EdgeS004G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P02LogY_exact : logCoordinate q11EdgeS004G007082P02LogDown = q11EdgeS004G007082P02LogY := by
  have hBridge1 : q11EdgeS004G007082P02LogDown = N3.frac (56200601561) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56200601561 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12518875175 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P02LogDown - (1 : Rat)) = N3.frac (-12518875175) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56200601561 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (124920078297 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P02LogDown + (1 : Rat)) = N3.frac (124920078297) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12518875175 : Int) * 68719476736 * (124920078297 : Int) = (-12518875175 : Int) * 68719476736 * (124920078297 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P02LogDown - (1 : Rat)) / (q11EdgeS004G007082P02LogDown + (1 : Rat))) = N3.frac (-12518875175) (124920078297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P02LogDown = ((q11EdgeS004G007082P02LogDown - (1 : Rat)) / (q11EdgeS004G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P02LogDown = N3.frac (-12518875175) (124920078297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt23 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12518875175 : Int) * 124920078297 = (-12518875175 : Int) * 124920078297 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P02LogDown = q11EdgeS004G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P02LogH0 : Rat := ((3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388 : Rat) / 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513)
def q11EdgeS004G007082P02LogH1 : Rat := ((72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819 : Rat) / 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457)
def q11EdgeS004G007082P02LogH2 : Rat := ((14034392472354412653873206086861279845286469492135026693249372545248 : Rat) / 69668253168202587687647035514573186991251343322381400287798081804365)
def q11EdgeS004G007082P02LogH3 : Rat := ((128561002588881666502037668060505169138576571 : Rat) / 892895062642821122746268004532495497037213497)
def q11EdgeS004G007082P02LogH4 : Rat := ((6409843914808881338812 : Rat) / 57218428526338238207433)
def q11EdgeS004G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P02LogP1 : Rat := ((156722235647231280625 : Rat) / 15605025961728610420209)
def q11EdgeS004G007082P02LogP2 : Rat := ((24561859146266291141832724369477500390625 : Rat) / 243516835266223942567164001236135135555603681)
def q11EdgeS004G007082P02LogP3 : Rat := ((3849389477055248602677527362320967346621691286823156494140625 : Rat) / 3800086536447413873871656482613082926795527817584440015698077189329)
def q11EdgeS004G007082P02LogP4 : Rat := ((603284924721025060351116679485314628548049225993716654490438919904297027587890625 : Rat) / 59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761)
def q11EdgeS004G007082P02LogP5 : Rat := ((94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625 : Rat) / 925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049)
def q11EdgeS004G007082P02LogP6 : Rat := ((14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625 : Rat) / 14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241)
theorem q11EdgeS004G007082P02LogH6_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 6 0 = q11EdgeS004G007082P02LogH6 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P02LogH5_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 5 1 = q11EdgeS004G007082P02LogH5 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15605025961728610420209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH6)) = q11EdgeS004G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 5 0 q11EdgeS004G007082P02LogH6 q11EdgeS004G007082P02LogH5 q11EdgeS004G007082P02LogH6_exact hBridge32
theorem q11EdgeS004G007082P02LogH4_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 4 2 = q11EdgeS004G007082P02LogH4 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH4 = N3.frac (6409843914808881338812) (57218428526338238207433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171655285579014714622299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (1 : Int) * (171655285579014714622299 : Int) = (156722235647231280625 : Int) * 15605025961728610420209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH5) = N3.frac (156722235647231280625) (171655285579014714622299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171655285579014714622299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57218428526338238207433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171655285579014714622299 + (156722235647231280625 : Int) * 9) * (57218428526338238207433 : Int) = (6409843914808881338812 : Int) * 9 * 171655285579014714622299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH5)) = N3.frac (6409843914808881338812) (57218428526338238207433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57218428526338238207433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57218428526338238207433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6409843914808881338812 : Int) * 57218428526338238207433 = (6409843914808881338812 : Int) * 57218428526338238207433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH5)) = q11EdgeS004G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 4 1 q11EdgeS004G007082P02LogH5 q11EdgeS004G007082P02LogH4 q11EdgeS004G007082P02LogH5_exact hBridge32
theorem q11EdgeS004G007082P02LogH3_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 3 3 = q11EdgeS004G007082P02LogH3 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH3 = N3.frac (128561002588881666502037668060505169138576571) (892895062642821122746268004532495497037213497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH4 = N3.frac (6409843914808881338812) (57218428526338238207433) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57218428526338238207433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (6409843914808881338812 : Int) * (892895062642821122746268004532495497037213497 : Int) = (1004565068478648966856524555862955276117500 : Int) * 15605025961728610420209 * 57218428526338238207433 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH4) = N3.frac (1004565068478648966856524555862955276117500) (892895062642821122746268004532495497037213497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 892895062642821122746268004532495497037213497 + (1004565068478648966856524555862955276117500 : Int) * 7) * (892895062642821122746268004532495497037213497 : Int) = (128561002588881666502037668060505169138576571 : Int) * 7 * 892895062642821122746268004532495497037213497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH4)) = N3.frac (128561002588881666502037668060505169138576571) (892895062642821122746268004532495497037213497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128561002588881666502037668060505169138576571 : Int) * 892895062642821122746268004532495497037213497 = (128561002588881666502037668060505169138576571 : Int) * 892895062642821122746268004532495497037213497 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH4)) = q11EdgeS004G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 3 2 q11EdgeS004G007082P02LogH4 q11EdgeS004G007082P02LogH3 q11EdgeS004G007082P02LogH4_exact hBridge32
theorem q11EdgeS004G007082P02LogH2_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 2 4 = q11EdgeS004G007082P02LogH2 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH2 = N3.frac (14034392472354412653873206086861279845286469492135026693249372545248) (69668253168202587687647035514573186991251343322381400287798081804365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH3 = N3.frac (128561002588881666502037668060505169138576571) (892895062642821122746268004532495497037213497) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (892895062642821122746268004532495497037213497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13933650633640517537529407102914637398250268664476280057559616360873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (128561002588881666502037668060505169138576571 : Int) * (13933650633640517537529407102914637398250268664476280057559616360873 : Int) = (20148367742779023268759796789328489407240165531749327137951236875 : Int) * 15605025961728610420209 * 892895062642821122746268004532495497037213497 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH3) = N3.frac (20148367742779023268759796789328489407240165531749327137951236875) (13933650633640517537529407102914637398250268664476280057559616360873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13933650633640517537529407102914637398250268664476280057559616360873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69668253168202587687647035514573186991251343322381400287798081804365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13933650633640517537529407102914637398250268664476280057559616360873 + (20148367742779023268759796789328489407240165531749327137951236875 : Int) * 5) * (69668253168202587687647035514573186991251343322381400287798081804365 : Int) = (14034392472354412653873206086861279845286469492135026693249372545248 : Int) * 5 * 13933650633640517537529407102914637398250268664476280057559616360873 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH3)) = N3.frac (14034392472354412653873206086861279845286469492135026693249372545248) (69668253168202587687647035514573186991251343322381400287798081804365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69668253168202587687647035514573186991251343322381400287798081804365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69668253168202587687647035514573186991251343322381400287798081804365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14034392472354412653873206086861279845286469492135026693249372545248 : Int) * 69668253168202587687647035514573186991251343322381400287798081804365 = (14034392472354412653873206086861279845286469492135026693249372545248 : Int) * 69668253168202587687647035514573186991251343322381400287798081804365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH3)) = q11EdgeS004G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 2 3 q11EdgeS004G007082P02LogH3 q11EdgeS004G007082P02LogH2 q11EdgeS004G007082P02LogH3_exact hBridge32
theorem q11EdgeS004G007082P02LogH1_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 1 5 = q11EdgeS004G007082P02LogH1 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH1 = N3.frac (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819) (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH2 = N3.frac (14034392472354412653873206086861279845286469492135026693249372545248) (69668253168202587687647035514573186991251343322381400287798081804365) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69668253168202587687647035514573186991251343322381400287798081804365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (14034392472354412653873206086861279845286469492135026693249372545248 : Int) * (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) = (439900272843611415180619335076912790857504171011595964906049553945851124843715759644000 : Int) * 15605025961728610420209 * 69668253168202587687647035514573186991251343322381400287798081804365 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH2) = N3.frac (439900272843611415180619335076912790857504171011595964906049553945851124843715759644000) (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 + (439900272843611415180619335076912790857504171011595964906049553945851124843715759644000 : Int) * 3) * (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) = (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819 : Int) * 3 * 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH2)) = N3.frac (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819) (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819 : Int) * 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 = (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819 : Int) * 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH2)) = q11EdgeS004G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 1 4 q11EdgeS004G007082P02LogH2 q11EdgeS004G007082P02LogH1 q11EdgeS004G007082P02LogH2_exact hBridge32
theorem q11EdgeS004G007082P02LogH0_exact : hsum (q11EdgeS004G007082P02LogY ^ 2) 0 6 = q11EdgeS004G007082P02LogH0 := by
  have hBridge1 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt2 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge6 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge8 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P02LogH0 = N3.frac (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388) (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P02LogH1 = N3.frac (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819) (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457) := rfl
  have hInt19 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (156722235647231280625 : Int) * (72918226899382471134462088080539662992039571420269310464871247974037580594082885065004819 : Int) * (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) = (11427907539103298373007523780784029829138463060870421628980566864294723506675577562420589517468220373166331875 : Int) * 15605025961728610420209 * 217434979879616579157844406236388250603546201747773143499895595260275188407717507916082457 := rfl
  have hBridge23 : ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH1) = N3.frac (11427907539103298373007523780784029829138463060870421628980566864294723506675577562420589517468220373166331875) (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 + (11427907539103298373007523780784029829138463060870421628980566864294723506675577562420589517468220373166331875 : Int) * 1) * (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) = (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388 : Int) * 1 * 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH1)) = N3.frac (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388) (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388 : Int) * 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 = (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388 : Int) * 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P02LogY ^ 2) * q11EdgeS004G007082P02LogH1)) = q11EdgeS004G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 0 5 q11EdgeS004G007082P02LogH1 q11EdgeS004G007082P02LogH0 q11EdgeS004G007082P02LogH1_exact hBridge32
theorem q11EdgeS004G007082P02LogP0_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P02LogP0 := by
  have hBridge1 : q11EdgeS004G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P02LogP1_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P02LogP1 := by
  have hBridge1 : q11EdgeS004G007082P02LogP1 = N3.frac (156722235647231280625) (15605025961728610420209) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (156722235647231280625 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 1 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP0 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156722235647231280625 : Int) * 15605025961728610420209 = (156722235647231280625 : Int) * 15605025961728610420209 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP0 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 0 q11EdgeS004G007082P02LogP0 q11EdgeS004G007082P02LogP1 q11EdgeS004G007082P02LogP0_exact hBridge19
theorem q11EdgeS004G007082P02LogP2_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P02LogP2 := by
  have hBridge1 : q11EdgeS004G007082P02LogP2 = N3.frac (24561859146266291141832724369477500390625) (243516835266223942567164001236135135555603681) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP1 = N3.frac (156722235647231280625) (15605025961728610420209) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243516835266223942567164001236135135555603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156722235647231280625 : Int) * (156722235647231280625 : Int) * (243516835266223942567164001236135135555603681 : Int) = (24561859146266291141832724369477500390625 : Int) * 15605025961728610420209 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP1 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (24561859146266291141832724369477500390625) (243516835266223942567164001236135135555603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243516835266223942567164001236135135555603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243516835266223942567164001236135135555603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24561859146266291141832724369477500390625 : Int) * 243516835266223942567164001236135135555603681 = (24561859146266291141832724369477500390625 : Int) * 243516835266223942567164001236135135555603681 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP1 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 1 q11EdgeS004G007082P02LogP1 q11EdgeS004G007082P02LogP2 q11EdgeS004G007082P02LogP1_exact hBridge19
theorem q11EdgeS004G007082P02LogP3_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P02LogP3 := by
  have hBridge1 : q11EdgeS004G007082P02LogP3 = N3.frac (3849389477055248602677527362320967346621691286823156494140625) (3800086536447413873871656482613082926795527817584440015698077189329) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP2 = N3.frac (24561859146266291141832724369477500390625) (243516835266223942567164001236135135555603681) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (243516835266223942567164001236135135555603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3800086536447413873871656482613082926795527817584440015698077189329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24561859146266291141832724369477500390625 : Int) * (156722235647231280625 : Int) * (3800086536447413873871656482613082926795527817584440015698077189329 : Int) = (3849389477055248602677527362320967346621691286823156494140625 : Int) * 243516835266223942567164001236135135555603681 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP2 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (3849389477055248602677527362320967346621691286823156494140625) (3800086536447413873871656482613082926795527817584440015698077189329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3800086536447413873871656482613082926795527817584440015698077189329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3800086536447413873871656482613082926795527817584440015698077189329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3849389477055248602677527362320967346621691286823156494140625 : Int) * 3800086536447413873871656482613082926795527817584440015698077189329 = (3849389477055248602677527362320967346621691286823156494140625 : Int) * 3800086536447413873871656482613082926795527817584440015698077189329 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP2 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 2 q11EdgeS004G007082P02LogP2 q11EdgeS004G007082P02LogP3 q11EdgeS004G007082P02LogP2_exact hBridge19
theorem q11EdgeS004G007082P02LogP4_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P02LogP4 := by
  have hBridge1 : q11EdgeS004G007082P02LogP4 = N3.frac (603284924721025060351116679485314628548049225993716654490438919904297027587890625) (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP3 = N3.frac (3849389477055248602677527362320967346621691286823156494140625) (3800086536447413873871656482613082926795527817584440015698077189329) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (3800086536447413873871656482613082926795527817584440015698077189329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3849389477055248602677527362320967346621691286823156494140625 : Int) * (156722235647231280625 : Int) * (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 : Int) = (603284924721025060351116679485314628548049225993716654490438919904297027587890625 : Int) * 3800086536447413873871656482613082926795527817584440015698077189329 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP3 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (603284924721025060351116679485314628548049225993716654490438919904297027587890625) (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (603284924721025060351116679485314628548049225993716654490438919904297027587890625 : Int) * 59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 = (603284924721025060351116679485314628548049225993716654490438919904297027587890625 : Int) * 59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP3 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 3 q11EdgeS004G007082P02LogP3 q11EdgeS004G007082P02LogP4 q11EdgeS004G007082P02LogP3_exact hBridge19
theorem q11EdgeS004G007082P02LogP5_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P02LogP5 := by
  have hBridge1 : q11EdgeS004G007082P02LogP5 = N3.frac (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625) (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP4 = N3.frac (603284924721025060351116679485314628548049225993716654490438919904297027587890625) (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603284924721025060351116679485314628548049225993716654490438919904297027587890625 : Int) * (156722235647231280625 : Int) * (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 : Int) = (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625 : Int) * 59300449058077248861230292609924068346421691385756311863607889616438687747559320340749761 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP4 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625) (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625 : Int) * 925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 = (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625 : Int) * 925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP4 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 4 q11EdgeS004G007082P02LogP4 q11EdgeS004G007082P02LogP5 q11EdgeS004G007082P02LogP4_exact hBridge19
theorem q11EdgeS004G007082P02LogP6_exact : (q11EdgeS004G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P02LogP6 := by
  have hBridge1 : q11EdgeS004G007082P02LogP6 = N3.frac (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625) (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241) := rfl
  have hBridge2 : q11EdgeS004G007082P02LogP5 = N3.frac (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625) (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049) := rfl
  have hBridge3 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hInt4 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge8 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge10 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge9.trans hBridge8
  have hInt11 : (925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94548162134550673358182661428488318876322932503955454933917642147624855215430845291638278961181640625 : Int) * (156722235647231280625 : Int) * (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 : Int) = (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625 : Int) * 925385047093460390329744465115855203011885638289726456593301830493165451013676888418749122717173445428326320049 * 15605025961728610420209 := rfl
  have hBridge15 : (q11EdgeS004G007082P02LogP5 * (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625) (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625 : Int) * 14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 = (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625 : Int) * 14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 := rfl
  have hBridge19 : (q11EdgeS004G007082P02LogP5 * (q11EdgeS004G007082P02LogY ^ 2)) = q11EdgeS004G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02LogY ^ 2) 5 q11EdgeS004G007082P02LogP5 q11EdgeS004G007082P02LogP6 q11EdgeS004G007082P02LogP5_exact hBridge19
def q11EdgeS004G007082P02LogPositive : QI := ⟨((1303129261085 : Rat) / 1099511627776), ((40722789409 : Rat) / 34359738368)⟩
theorem q11EdgeS004G007082P02LogPositive_exact : logPos q11EdgeS004G007082P02LogArgument q11EdgeS004G007082P02LogK = q11EdgeS004G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P02LogArgument q11EdgeS004G007082P02LogK q11EdgeS004G007082P02LogDown q11EdgeS004G007082P02LogUp q11EdgeS004G007082P02LogY q11EdgeS004G007082P02LogH0 q11EdgeS004G007082P02LogP6 q11EdgeS004G007082P02LogPositive
    q11EdgeS004G007082P02LogDown_exact q11EdgeS004G007082P02LogUp_exact q11EdgeS004G007082P02LogY_exact q11EdgeS004G007082P02LogH0_exact q11EdgeS004G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02LogDown = N3.frac (56200601561) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G007082P02LogUp = N3.frac (899209624977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P02LogY = N3.frac (-12518875175) (124920078297) := rfl
  have hBridge7 : q11EdgeS004G007082P02LogH0 = N3.frac (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388) (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513) := rfl
  have hBridge8 : q11EdgeS004G007082P02LogP6 = N3.frac (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625) (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56200601561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56200601560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (124920078297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124920078296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12518875175 : Int) * 1 < (0 : Int) * 124920078297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12518875174 rfl
  have hBridge16 : q11EdgeS004G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082P02LogY) = N3.frac (12518875175) (124920078297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12518875175) (124920078297))
  have hInt18 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12518875175 : Int) * (3404506413548458062915403895872253107539385803456534095804420612005901377223490835097834039480437520277029505388 : Int) * (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) = (-42620590823700075303360237957133434399291422269639433883507032854898985704821469842346293253121619170734663797744361942900 : Int) * 124920078297 * 3393078506009354764542396372091469077710247340395663674175440045141606653716815257535413449962969299903863173513 := rfl
  have hBridge22 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0) = N3.frac (-42620590823700075303360237957133434399291422269639433883507032854898985704821469842346293253121619170734663797744361942900) (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42620590823700075303360237957133434399291422269639433883507032854898985704821469842346293253121619170734663797744361942900 : Int) * (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) = (-85241181647400150606720475914266868798582844539278867767014065709797971409642939684692586506243238341469327595488723885800 : Int) * 1 * 423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) = N3.frac (-85241181647400150606720475914266868798582844539278867767014065709797971409642939684692586506243238341469327595488723885800) (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1803928088606528381808621690379347314527595075536799960427815838127725619283487065937633272581142487393092697743186719473480253821078924305459577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12518875175 : Int) * (14817799346063680308534708113893615284721305047949897833275877158139957526401438905208294149583159856033384799957275390625 : Int) * (1803928088606528381808621690379347314527595075536799960427815838127725619283487065937633272581142487393092697743186719473480253821078924305459577 : Int) = (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 124920078297 * 14440657684488902172438747157723031590517055978409125992062744457180778541467095778805916421824402880305958841078508962131476511470241 := rfl
  have hBridge32 : ((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) = N3.frac (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375) (1803928088606528381808621690379347314527595075536799960427815838127725619283487065937633272581142487393092697743186719473480253821078924305459577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (124920078297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12518875175 : Int) * (-12518875175 : Int) * (15605025961728610420209 : Int) = (156722235647231280625 : Int) * 124920078297 * 124920078297 := rfl
  have hBridge37 : (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) = N3.frac (156722235647231280625) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082P02LogY ^ 2) = (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogY) := pow_two q11EdgeS004G007082P02LogY
  have hBridge39 : (q11EdgeS004G007082P02LogY ^ 2) = N3.frac (156722235647231280625) (15605025961728610420209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15605025961728610420209 - (156722235647231280625 : Int) * 1) * (15605025961728610420209 : Int) = (15448303726081379139584 : Int) * 1 * 15605025961728610420209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2)) = N3.frac (15448303726081379139584) (15605025961728610420209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1803928088606528381808621690379347314527595075536799960427815838127725619283487065937633272581142487393092697743186719473480253821078924305459577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15605025961728610420209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1785811127847436207675416462239286649767947095006971724975351338320008395079224372367462935914149546307439438496509175201699308201315753579773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15448303726081379139584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 15605025961728610420209 * (1785811127847436207675416462239286649767947095006971724975351338320008395079224372367462935914149546307439438496509175201699308201315753579773952 : Int) = (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 1803928088606528381808621690379347314527595075536799960427815838127725619283487065937633272581142487393092697743186719473480253821078924305459577 * (15448303726081379139584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))) = N3.frac (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375) (1785811127847436207675416462239286649767947095006971724975351338320008395079224372367462935914149546307439438496509175201699308201315753579773952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1785811127847436207675416462239286649767947095006971724975351338320008395079224372367462935914149546307439438496509175201699308201315753579773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * (892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 : Int) = (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 1 * 1785811127847436207675416462239286649767947095006971724975351338320008395079224372367462935914149546307439438496509175201699308201315753579773952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2)))) = N3.frac (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375) (892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G007082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899209624977 : Int) * 68719476736 - (56200601561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899209624976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56200601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (899209624976 : Int) = (1 : Int) * 1099511627776 * (56200601561 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) / q11EdgeS004G007082P02LogDown) = N3.frac (1) (899209624976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-85241181647400150606720475914266868798582844539278867767014065709797971409642939684692586506243238341469327595488723885800 : Int) * 892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 - (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361) * (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) = (-1975247496090707652259722193205903747054459633905978340076203861291607849060971508416603720168304752327538813704541812657433339896332500755838925 : Int) * 423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 * 892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) = N3.frac (-1975247496090707652259722193205903747054459633905978340076203861291607849060971508416603720168304752327538813704541812657433339896332500755838925) (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1975247496090707652259722193205903747054459633905978340076203861291607849060971508416603720168304752327538813704541812657433339896332500755838925 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) * (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Int) = (5550805060858527761026801291196344422439996643111427510968406604042032300945341535571267271518505464657572578557637937787375840605704337418696900625697384071887 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogK : Rat) * L2.lo)) = N3.frac (5550805060858527761026801291196344422439996643111427510968406604042032300945341535571267271518505464657572578557637937787375840605704337418696900625697384071887) (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-85241181647400150606720475914266868798582844539278867767014065709797971409642939684692586506243238341469327595488723885800 : Int) * 892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 + (185502180381567841383651498032893852978898102558382160628783667481387863452821380594691291833314356519752914943407475948333740234375 : Int) * 423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361) * (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) = (-1975247496086626604291327700695463414097735969140442581819919453757774608376380975420641649795221543907205897861107248528678375425469158470682675 : Int) * 423863632638556382201086154177675062833318475241462317137274667353518717634680728036808067419641016694597862208018856547361 * 892905563923718103837708231119643324883973547503485862487675669160004197539612186183731467957074773153719719248254587600849654100657876789886976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) = N3.frac (-1975247496086626604291327700695463414097735969140442581819919453757774608376380975420641649795221543907205897861107248528678375425469158470682675) (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899209624976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1975247496086626604291327700695463414097735969140442581819919453757774608376380975420641649795221543907205897861107248528678375425469158470682675 : Int) * 899209624976 + (1 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) * (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) = (-1975247496075703721650449553594228964930506800131339494118031455625848758143265124844052776581304178304427970212526321500348643398535772650047539 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 * 899209624976 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) / q11EdgeS004G007082P02LogDown)) = N3.frac (-1975247496075703721650449553594228964930506800131339494118031455625848758143265124844052776581304178304427970212526321500348643398535772650047539) (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1975247496075703721650449553594228964930506800131339494118031455625848758143265124844052776581304178304427970212526321500348643398535772650047539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736) * (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Int) = (5550805060865682192669770690657135333355553748585551942152040324302097274725227422857487362352585227173190395381154371582573580360027499990131912675474640698673 : Int) * 9821961203160899142214790542316076573723709022538344487364432360760046172935734048021046147527822504690916911730800463609346195107236644688756736 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) / q11EdgeS004G007082P02LogDown)) + ((q11EdgeS004G007082P02LogK : Rat) * L2.hi)) = N3.frac (5550805060865682192669770690657135333355553748585551942152040324302097274725227422857487362352585227173190395381154371582573580360027499990131912675474640698673) (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1303129261085 : Int) * 4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 ≤ (5550805060858527761026801291196344422439996643111427510968406604042032300945341535571267271518505464657572578557637937787375840605704337418696900625697384071887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828611599903773940275902100087720680414694219393657489973239574153753388048675189402618737744465617474354200452271412385282476778093630446643656065530369933312 rfl
  have hInt115 : (5550805060858527761026801291196344422439996643111427510968406604042032300945341535571267271518505464657572578557637937787375840605704337418696900625697384071887 : Int) * 1099511627776 < ((1303129261085 : Int)+1) * 4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854864468192815692814494085937935339618049722170113036609684487030198072282161129577143409933824990307493234416922839442599429305603042321356343934469630066687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogK : Rat) * L2.lo))) = N3.frac (1303129261085) 1099511627776 := root129_rdn_cert (1303129261085 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1303129261088 : Int)-1) * 4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 < (5550805060865682192669770690657135333355553748585551942152040324302097274725227422857487362352585227173190395381154371582573580360027499990131912675474640698673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328040245284001141386500877186408162086679915353322570514060820030941924988917838616711660954338799842611169158287157801405476669488263959409428006688153141247 rfl
  have hInt119 : (5550805060865682192669770690657135333355553748585551942152040324302097274725227422857487362352585227173190395381154371582573580360027499990131912675474640698673 : Int) * 1099511627776 ≤ (1303129261088 : Int) * 4683476068096589633090396186025656020032743941563770526582924061183951460330836318979762147678290607781847434869194251827881906083696672768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2355435822812588491703895308839247857946064026210447956068863241153009535341918480363050486723951807939236265710907094026476429414208408808590571993311846858752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) / q11EdgeS004G007082P02LogDown)) + ((q11EdgeS004G007082P02LogK : Rat) * L2.hi))) = N3.frac (1303129261088) 1099511627776 := root129_rup_cert (1303129261088 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082P02LogPositive.lo = N3.frac (1303129261085) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G007082P02LogPositive.hi = N3.frac (40722789409) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1303129261085 : Int) * 1099511627776 = (1303129261085 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogK : Rat) * L2.lo))) = q11EdgeS004G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1303129261088 : Int) * 34359738368 = (40722789409 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082P02LogY * q11EdgeS004G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P02LogY) * q11EdgeS004G007082P02LogP6) / ((1 : Rat) - (q11EdgeS004G007082P02LogY ^ 2))))) + ((q11EdgeS004G007082P02LogUp - q11EdgeS004G007082P02LogDown) / q11EdgeS004G007082P02LogDown)) + ((q11EdgeS004G007082P02LogK : Rat) * L2.hi))) = q11EdgeS004G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082P02LogValue : QI := ⟨((1303129261085 : Rat) / 1099511627776), ((40722789409 : Rat) / 34359738368)⟩
theorem q11EdgeS004G007082P02LogValue_exact : logI q11EdgeS004G007082P02LogArgument = q11EdgeS004G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P02LogArgument q11EdgeS004G007082P02LogK q11EdgeS004G007082P02LogPositive q11EdgeS004G007082P02LogValue q11EdgeS004G007082P02LogK_exact q11EdgeS004G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02LogArgument = N3.frac (155465442366418326623354745291744539418281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (155465442366418326623354745291744539418281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155465442366418326623354745291744539418280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P02LogPositive.lo = N3.frac (1303129261085) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082P02LogPositive.hi = N3.frac (40722789409) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G007082P02LogValue.lo = N3.frac (1303129261085) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082P02LogValue.hi = N3.frac (40722789409) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1303129261085 : Int) * 1099511627776 = (1303129261085 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082P02LogPositive.lo = q11EdgeS004G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40722789409 : Int) * 34359738368 = (40722789409 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G007082P02LogPositive.hi = q11EdgeS004G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P02AtanMagnitude : Rat := ((369576437841609411341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082P02AtanReduced : Rat := ((137399777870000000000 : Rat) / 369576437841609411341)
def q11EdgeS004G007082P02AtanRatio : Rat := ((180022673638390588659 : Rat) / 1615705529236437645364)
def q11EdgeS004G007082P02AtanDown : Rat := ((30627026297 : Rat) / 274877906944)
def q11EdgeS004G007082P02AtanUp : Rat := ((122508105189 : Rat) / 1099511627776)
def q11EdgeS004G007082P02AtanIndex : Nat := 1
theorem q11EdgeS004G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P02AtanArgument = q11EdgeS004G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P02AtanArgument = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (369576437841609411341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369576437841609411341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P02AtanMagnitude = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (369576437841609411341 : Int) * 137399777870000000000 = (369576437841609411341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P02AtanArgument = q11EdgeS004G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P02AtanMagnitude = q11EdgeS004G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P02AtanMagnitude = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (369576437841609411341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232176659971609411340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (369576437841609411341 : Int) = (137399777870000000000 : Int) * 1 * (369576437841609411341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P02AtanMagnitude) = N3.frac (137399777870000000000) (369576437841609411341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P02AtanReduced = N3.frac (137399777870000000000) (369576437841609411341) := rfl
  have hInt14 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 369576437841609411341 = (137399777870000000000 : Int) * 369576437841609411341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P02AtanMagnitude) = q11EdgeS004G007082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P02AtanIndex_exact : atIdx q11EdgeS004G007082P02AtanReduced = q11EdgeS004G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P02AtanReduced = N3.frac (137399777870000000000) (369576437841609411341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (369576437841609411341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369576437841609411340 rfl
  have hInt12 : (1 : Int) * 369576437841609411341 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729621785118390588659 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (369576437841609411341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369576437841609411340 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137399777870000000000 : Int) * 8 < (3 : Int) * 369576437841609411341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531090564828234022 rfl
  have hBridge25 : q11EdgeS004G007082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082P02AtanIndex]
theorem q11EdgeS004G007082P02AtanRatio_exact : (q11EdgeS004G007082P02AtanReduced - (q11EdgeS004G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P02AtanReduced * ((q11EdgeS004G007082P02AtanIndex : Rat) / 4)) = q11EdgeS004G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P02AtanReduced = N3.frac (137399777870000000000) (369576437841609411341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1478305751366437645364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (1 : Int) * 369576437841609411341) * (1478305751366437645364 : Int) = (180022673638390588659 : Int) * 369576437841609411341 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082P02AtanReduced - ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (180022673638390588659) (1478305751366437645364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (369576437841609411341 : Int) = (34349944467500000000 : Int) * 369576437841609411341 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082P02AtanReduced * ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (369576437841609411341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 369576437841609411341 + (34349944467500000000 : Int) * 1) * (369576437841609411341 : Int) = (403926382309109411341 : Int) * 1 * 369576437841609411341 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P02AtanReduced * ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (403926382309109411341) (369576437841609411341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1478305751366437645364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (369576437841609411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1615705529236437645364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403926382309109411341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180022673638390588659 : Int) * 369576437841609411341 * (1615705529236437645364 : Int) = (180022673638390588659 : Int) * 1478305751366437645364 * (403926382309109411341 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P02AtanReduced - ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P02AtanReduced * ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180022673638390588659) (1615705529236437645364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P02AtanRatio = N3.frac (180022673638390588659) (1615705529236437645364) := rfl
  have hInt35 : (1615705529236437645364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1615705529236437645364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180022673638390588659 : Int) * 1615705529236437645364 = (180022673638390588659 : Int) * 1615705529236437645364 := rfl
  have hBridge38 : ((q11EdgeS004G007082P02AtanReduced - ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P02AtanReduced * ((q11EdgeS004G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P02AtanDown_exact : rdn q11EdgeS004G007082P02AtanRatio = q11EdgeS004G007082P02AtanDown := by
  have hBridge1 : q11EdgeS004G007082P02AtanRatio = N3.frac (180022673638390588659) (1615705529236437645364) := rfl
  have hInt2 : 0 < (1615705529236437645364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122508105188 : Int) * 1615705529236437645364 ≤ (180022673638390588659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203728160679982443952 rfl
  have hInt4 : (180022673638390588659 : Int) * 1099511627776 < ((122508105188 : Int)+1) * 1615705529236437645364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1411977368556455201411 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P02AtanRatio) = N3.frac (122508105188) 1099511627776 := root129_rdn_cert (122508105188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122508105188 : Int) * 274877906944 = (30627026297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P02AtanRatio) = q11EdgeS004G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P02AtanUp_exact : rup q11EdgeS004G007082P02AtanRatio = q11EdgeS004G007082P02AtanUp := by
  have hBridge1 : q11EdgeS004G007082P02AtanRatio = N3.frac (180022673638390588659) (1615705529236437645364) := rfl
  have hInt2 : 0 < (1615705529236437645364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122508105189 : Int)-1) * 1615705529236437645364 < (180022673638390588659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203728160679982443951 rfl
  have hInt4 : (180022673638390588659 : Int) * 1099511627776 ≤ (122508105189 : Int) * 1615705529236437645364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1411977368556455201412 rfl
  have hBridge5 : (rup q11EdgeS004G007082P02AtanRatio) = N3.frac (122508105189) 1099511627776 := root129_rup_cert (122508105189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P02AtanUp = N3.frac (122508105189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122508105189 : Int) * 1099511627776 = (122508105189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P02AtanRatio) = q11EdgeS004G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P02AtanH0 : Rat := ((1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059 : Rat) / (495 * 2 ^ 380))
def q11EdgeS004G007082P02AtanH1 : Rat := ((5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029 : Rat) / (495 * 2 ^ 304))
def q11EdgeS004G007082P02AtanH2 : Rat := ((42329491539640643740782609297399421953769138966827285959637240123150979 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G007082P02AtanH3 : Rat := ((559788190204689175320019190374842672365018843359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G007082P02AtanH4 : Rat := ((822694368326883391820615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P02AtanP1 : Rat := ((938014739797129532209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G007082P02AtanP2 : Rat := ((879871652076676621843849948021739168419681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G007082P02AtanP3 : Rat := ((825332578777574307850101846718529732501422023963251981319005329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G007082P02AtanP4 : Rat := ((774174124128140275868934383949388315063809824297857994237296699496755255706948141761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G007082P02AtanP5 : Rat := ((726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G007082P02AtanP6 : Rat := ((681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G007082P02AtanH6_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 6 0 = q11EdgeS004G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P02AtanH5_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 5 1 = q11EdgeS004G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-938014739797129532209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH6)) = q11EdgeS004G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 5 0 q11EdgeS004G007082P02AtanH6 q11EdgeS004G007082P02AtanH5 q11EdgeS004G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_584d5cbe8d0808f7 : q11EdgeS004G007082P02AtanH4 = N3.frac (822694368326883391820615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanH4_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 4 2 = q11EdgeS004G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH4 = N3.frac (822694368326883391820615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_584d5cbe8d0808f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-938014739797129532209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-938014739797129532209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH5) = N3.frac (-938014739797129532209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-938014739797129532209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822694368326883391820615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH5)) = N3.frac (822694368326883391820615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822694368326883391820615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822694368326883391820615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH5)) = q11EdgeS004G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 4 1 q11EdgeS004G007082P02AtanH5 q11EdgeS004G007082P02AtanH4 q11EdgeS004G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_904f6837ff0428b3 : q11EdgeS004G007082P02AtanH3 = N3.frac (559788190204689175320019190374842672365018843359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanH3_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 3 3 = q11EdgeS004G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH3 = N3.frac (559788190204689175320019190374842672365018843359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_904f6837ff0428b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH4 = N3.frac (822694368326883391820615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_584d5cbe8d0808f7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-938014739797129532209 : Int) * (822694368326883391820615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-771699443838705368437436218165343091792688535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH4) = N3.frac (-771699443838705368437436218165343091792688535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-771699443838705368437436218165343091792688535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559788190204689175320019190374842672365018843359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH4)) = N3.frac (559788190204689175320019190374842672365018843359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559788190204689175320019190374842672365018843359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559788190204689175320019190374842672365018843359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH4)) = q11EdgeS004G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 3 2 q11EdgeS004G007082P02AtanH4 q11EdgeS004G007082P02AtanH3 q11EdgeS004G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f40a98e740b0bc2e : q11EdgeS004G007082P02AtanH2 = N3.frac (42329491539640643740782609297399421953769138966827285959637240123150979) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanH2_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 2 4 = q11EdgeS004G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH2 = N3.frac (42329491539640643740782609297399421953769138966827285959637240123150979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f40a98e740b0bc2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH3 = N3.frac (559788190204689175320019190374842672365018843359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_904f6837ff0428b3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-938014739797129532209 : Int) * (559788190204689175320019190374842672365018843359 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-75012796225193938793988520087934606654419559695396170086175702321433 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH3) = N3.frac (-75012796225193938793988520087934606654419559695396170086175702321433) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-75012796225193938793988520087934606654419559695396170086175702321433 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42329491539640643740782609297399421953769138966827285959637240123150979 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH3)) = N3.frac (42329491539640643740782609297399421953769138966827285959637240123150979) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42329491539640643740782609297399421953769138966827285959637240123150979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42329491539640643740782609297399421953769138966827285959637240123150979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH3)) = q11EdgeS004G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 2 3 q11EdgeS004G007082P02AtanH3 q11EdgeS004G007082P02AtanH2 q11EdgeS004G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7f1b74f205ce1ed : q11EdgeS004G007082P02AtanH1 = N3.frac (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanH1_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 1 5 = q11EdgeS004G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH1 = N3.frac (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e7f1b74f205ce1ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH2 = N3.frac (42329491539640643740782609297399421953769138966827285959637240123150979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f40a98e740b0bc2e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-938014739797129532209 : Int) * (42329491539640643740782609297399421953769138966827285959637240123150979 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-39705686992300814381940752440892757367514044336458224866515238354700500298982626441350382611 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH2) = N3.frac (-39705686992300814381940752440892757367514044336458224866515238354700500298982626441350382611) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-39705686992300814381940752440892757367514044336458224866515238354700500298982626441350382611 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH2)) = N3.frac (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH2)) = q11EdgeS004G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 1 4 q11EdgeS004G007082P02AtanH2 q11EdgeS004G007082P02AtanH1 q11EdgeS004G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1528aa22dfd3116 : q11EdgeS004G007082P02AtanH0 = N3.frac (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanH0_exact : hsum (-q11EdgeS004G007082P02AtanDown ^ 2) 0 6 = q11EdgeS004G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge8 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (-938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P02AtanH0 = N3.frac (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1528aa22dfd3116
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P02AtanH1 = N3.frac (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e7f1b74f205ce1ed
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-938014739797129532209 : Int) * (5338069290530742453366755864959865587808362514941613476812895547940866131076226277882818690029 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-5007187676576242230331036419132746664570507577039537990765229892955567027724287533412277576721638842732178942644061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH1) = N3.frac (-5007187676576242230331036419132746664570507577039537990765229892955567027724287533412277576721638842732178942644061) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-5007187676576242230331036419132746664570507577039537990765229892955567027724287533412277576721638842732178942644061 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH1)) = N3.frac (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P02AtanDown ^ 2)) * q11EdgeS004G007082P02AtanH1)) = q11EdgeS004G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P02AtanDown ^ 2) 0 5 q11EdgeS004G007082P02AtanH1 q11EdgeS004G007082P02AtanH0 q11EdgeS004G007082P02AtanH1_exact hBridge33
theorem q11EdgeS004G007082P02AtanP0_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19208af35d2a5a6e : q11EdgeS004G007082P02AtanP1 = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP1_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP1 = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_19208af35d2a5a6e
  have hBridge2 : q11EdgeS004G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP0 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (938014739797129532209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (938014739797129532209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP0 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 0 q11EdgeS004G007082P02AtanP0 q11EdgeS004G007082P02AtanP1 q11EdgeS004G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2e08c1151349108 : q11EdgeS004G007082P02AtanP2 = N3.frac (879871652076676621843849948021739168419681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP2_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP2 = N3.frac (879871652076676621843849948021739168419681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2e08c1151349108
  have hBridge2 : q11EdgeS004G007082P02AtanP1 = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_19208af35d2a5a6e
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (938014739797129532209 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (879871652076676621843849948021739168419681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP1 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (879871652076676621843849948021739168419681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (879871652076676621843849948021739168419681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (879871652076676621843849948021739168419681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP1 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 1 q11EdgeS004G007082P02AtanP1 q11EdgeS004G007082P02AtanP2 q11EdgeS004G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94c9b7e9d8501b75 : q11EdgeS004G007082P02AtanP3 = N3.frac (825332578777574307850101846718529732501422023963251981319005329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP3_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP3 = N3.frac (825332578777574307850101846718529732501422023963251981319005329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94c9b7e9d8501b75
  have hBridge2 : q11EdgeS004G007082P02AtanP2 = N3.frac (879871652076676621843849948021739168419681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2e08c1151349108
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (879871652076676621843849948021739168419681 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (825332578777574307850101846718529732501422023963251981319005329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP2 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (825332578777574307850101846718529732501422023963251981319005329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (825332578777574307850101846718529732501422023963251981319005329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (825332578777574307850101846718529732501422023963251981319005329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP2 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 2 q11EdgeS004G007082P02AtanP2 q11EdgeS004G007082P02AtanP3 q11EdgeS004G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28c067e8830334bc : q11EdgeS004G007082P02AtanP4 = N3.frac (774174124128140275868934383949388315063809824297857994237296699496755255706948141761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP4_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP4 = N3.frac (774174124128140275868934383949388315063809824297857994237296699496755255706948141761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_28c067e8830334bc
  have hBridge2 : q11EdgeS004G007082P02AtanP3 = N3.frac (825332578777574307850101846718529732501422023963251981319005329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94c9b7e9d8501b75
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (825332578777574307850101846718529732501422023963251981319005329 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (774174124128140275868934383949388315063809824297857994237296699496755255706948141761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP3 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (774174124128140275868934383949388315063809824297857994237296699496755255706948141761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (774174124128140275868934383949388315063809824297857994237296699496755255706948141761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (774174124128140275868934383949388315063809824297857994237296699496755255706948141761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP3 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 3 q11EdgeS004G007082P02AtanP3 q11EdgeS004G007082P02AtanP4 q11EdgeS004G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a61bdf1087e45ee8 : q11EdgeS004G007082P02AtanP5 = N3.frac (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP5_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP5 = N3.frac (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a61bdf1087e45ee8
  have hBridge2 : q11EdgeS004G007082P02AtanP4 = N3.frac (774174124128140275868934383949388315063809824297857994237296699496755255706948141761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_28c067e8830334bc
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (774174124128140275868934383949388315063809824297857994237296699496755255706948141761 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP4 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP4 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 4 q11EdgeS004G007082P02AtanP4 q11EdgeS004G007082P02AtanP5 q11EdgeS004G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_00d9a61b280249d0 : q11EdgeS004G007082P02AtanP6 = N3.frac (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanP6_exact : (q11EdgeS004G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P02AtanP6 = N3.frac (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_00d9a61b280249d0
  have hBridge2 : q11EdgeS004G007082P02AtanP5 = N3.frac (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a61bdf1087e45ee8
  have hBridge3 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30627026297 : Int) * (30627026297 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (938014739797129532209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P02AtanDown ^ 2) = (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanDown) := pow_two q11EdgeS004G007082P02AtanDown
  have hBridge10 : (q11EdgeS004G007082P02AtanDown ^ 2) = N3.frac (938014739797129532209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726186739601728160839163242444947146037120846202896557951451392471097648339419384375521165211967747480049 : Int) * (938014739797129532209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P02AtanP5 * (q11EdgeS004G007082P02AtanDown ^ 2)) = N3.frac (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P02AtanP5 * (q11EdgeS004G007082P02AtanDown ^ 2)) = q11EdgeS004G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P02AtanDown ^ 2) 5 q11EdgeS004G007082P02AtanP5 q11EdgeS004G007082P02AtanP6 q11EdgeS004G007082P02AtanP5_exact hBridge19
def q11EdgeS004G007082P02AtanSeries : QI := ⟨((36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049 : Rat) / (6435 * 2 ^ 494)), ((36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS004G007082P02AtanShifted : QI := ⟨((11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313 : Rat) / (613689422607421875 * 2 ^ 494)), ((11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G007082P02AtanPositive : QI := ⟨((38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Rat) / (613689422607421875 * 2 ^ 494)), ((38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G007082P02AtanValue : QI := ⟨((1335747049135 : Rat) / 1099511627776), ((1335747049137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_20eb5ddcbeaa394b : q11EdgeS004G007082P02AtanSeries.lo = N3.frac (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dc39513d24d7793 : q11EdgeS004G007082P02AtanSeries.hi = N3.frac (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanSeries_exact : atser q11EdgeS004G007082P02AtanRatio = q11EdgeS004G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P02AtanRatio q11EdgeS004G007082P02AtanDown q11EdgeS004G007082P02AtanUp q11EdgeS004G007082P02AtanH0 q11EdgeS004G007082P02AtanP6 q11EdgeS004G007082P02AtanSeries
    q11EdgeS004G007082P02AtanDown_exact q11EdgeS004G007082P02AtanUp_exact q11EdgeS004G007082P02AtanH0_exact q11EdgeS004G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02AtanDown = N3.frac (30627026297) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082P02AtanUp = N3.frac (122508105189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P02AtanH0 = N3.frac (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1528aa22dfd3116
  have hBridge7 : q11EdgeS004G007082P02AtanP6 = N3.frac (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_00d9a61b280249d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (30627026297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30627026297 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (30627026297 : Int) * (1213992379024377958399551766679060305430083926102985218298885097300896450277970665757216584683780438794722874507473059 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (37180976516737214935970243991092388333656032299673133011042239480815959304337360539940869756634670928340176462367808301012032523 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) = N3.frac (37180976516737214935970243991092388333656032299673133011042239480815959304337360539940869756634670928340176462367808301012032523) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30627026297 : Int) * (681173865591640900773602193658094927395933166818768904133746219720619933463701990220106523297205756344910525319377897930398241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) = N3.frac (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat)) = N3.frac (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((37180976516737214935970243991092388333656032299673133011042239480815959304337360539940869756634670928340176462367808301012032523 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) - ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat))) = N3.frac (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((37180976516737214935970243991092388333656032299673133011042239480815959304337360539940869756634670928340176462367808301012032523 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20862329894304329331373882028583359968277550831012923060070117476507766695335191149442439307164763846195349261068671203594888802789543577 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (36521097039034991222765426913344410092786651682957614280321675554096820638325592808927639833094222896088722665794928275533577523863703556883961327352279 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) + ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat))) = N3.frac (36521097039034991222765426913344410092786651682957614280321675554096820638325592808927639833094222896088722665794928275533577523863703556883961327352279) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((122508105189 : Int) * 274877906944 - (30627026297 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G007082P02AtanUp - q11EdgeS004G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((36521097039034991222765426913344410092786651682957614280321675554096820638325592808927639833094222896088722665794928275533577523863703556883961327352279 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) + ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P02AtanUp - q11EdgeS004G007082P02AtanDown)) = N3.frac (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082P02AtanSeries.lo = N3.frac (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20eb5ddcbeaa394b
  have hBridge52 : q11EdgeS004G007082P02AtanSeries.hi = N3.frac (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dc39513d24d7793
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) - ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat))) = q11EdgeS004G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanH0) + ((q11EdgeS004G007082P02AtanDown * q11EdgeS004G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P02AtanUp - q11EdgeS004G007082P02AtanDown)) = q11EdgeS004G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3304c58c275f71b : q11EdgeS004G007082P02AtanShifted.lo = N3.frac (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25c74b9d118f69fd : q11EdgeS004G007082P02AtanShifted.hi = N3.frac (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanShifted_exact : atanS q11EdgeS004G007082P02AtanReduced = q11EdgeS004G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P02AtanReduced q11EdgeS004G007082P02AtanRatio q11EdgeS004G007082P02AtanIndex q11EdgeS004G007082P02AtanSeries q11EdgeS004G007082P02AtanShifted
    q11EdgeS004G007082P02AtanIndex_exact q11EdgeS004G007082P02AtanRatio_exact q11EdgeS004G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P02AtanSeries.lo = N3.frac (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20eb5ddcbeaa394b
  have hBridge9 : q11EdgeS004G007082P02AtanSeries.hi = N3.frac (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dc39513d24d7793
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (36521097039014337516170065627306349949578354156589019504998972760267351222023850119899257993856274881174629549587194879765119539372144616969199679211049 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082P02AtanSeries.lo) = N3.frac (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (36521097039334332482979329655148243609827247470385817938307140624043149561956147293344261633836881418414679052635472712431902186583850447218689987279319 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082P02AtanSeries.hi) = N3.frac (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P02AtanShifted.lo = N3.frac (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3304c58c275f71b
  have hBridge21 : q11EdgeS004G007082P02AtanShifted.hi = N3.frac (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25c74b9d118f69fd
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082P02AtanSeries.lo) = q11EdgeS004G007082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082P02AtanSeries.hi) = q11EdgeS004G007082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_40a4f6d5871e3ac8 : q11EdgeS004G007082P02AtanPositive.lo = N3.frac (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83b05537c7fb5780 : q11EdgeS004G007082P02AtanPositive.hi = N3.frac (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P02AtanPositive_exact : atanP q11EdgeS004G007082P02AtanMagnitude = q11EdgeS004G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P02AtanMagnitude q11EdgeS004G007082P02AtanReduced q11EdgeS004G007082P02AtanShifted q11EdgeS004G007082P02AtanPositive
    q11EdgeS004G007082P02AtanReduced_exact q11EdgeS004G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02AtanMagnitude = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (369576437841609411341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232176659971609411340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P02AtanShifted.lo = N3.frac (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3304c58c275f71b
  have hBridge24 : q11EdgeS004G007082P02AtanShifted.hi = N3.frac (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25c74b9d118f69fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (11172364000283560732527905902796238154874443460965009648489751950723670192935358117175998514551153851843263894395033222388459123752209157365927573905369347919354924071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P02AtanShifted.hi) = N3.frac (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (11172364000253043634342602937594048858207167252145312893049589938125415903313771050811892761072020335435191699515793174764935052407072289530024397525994448936418276313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P02AtanShifted.lo) = N3.frac (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P02AtanPositive.lo = N3.frac (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40a4f6d5871e3ac8
  have hBridge46 : q11EdgeS004G007082P02AtanPositive.hi = N3.frac (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83b05537c7fb5780
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P02AtanShifted.hi) = q11EdgeS004G007082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P02AtanShifted.lo) = q11EdgeS004G007082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P02AtanValue_exact : atanI q11EdgeS004G007082P02AtanArgument = q11EdgeS004G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P02AtanArgument q11EdgeS004G007082P02AtanMagnitude q11EdgeS004G007082P02AtanPositive q11EdgeS004G007082P02AtanValue
    q11EdgeS004G007082P02AtanMagnitude_exact q11EdgeS004G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02AtanArgument = N3.frac (369576437841609411341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (369576437841609411341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369576437841609411341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P02AtanPositive.lo = N3.frac (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40a4f6d5871e3ac8
  have hBridge10 : q11EdgeS004G007082P02AtanPositive.hi = N3.frac (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83b05537c7fb5780
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1335747049135 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24713931736236934289818440575773004265124548466690163505250281111611500599763766870581140558688555745654331030024724739965473867308991728403277106531092214739657293824 rfl
  have hInt13 : (38132114888697477024640950419682580859745981588637819394625673003044875098711321804929173224865069383556707850444288268329814514776657473016064825741642886120217637849 : Int) * 1099511627776 < ((1335747049135 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6674274390768393849151212820662972574707059420886538613153898630871729305400595262972249711957648683116741316485043413678600700653852202762312397468907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P02AtanPositive.lo) = N3.frac (1335747049135) 1099511627776 := root129_rdn_cert (1335747049135 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1335747049137 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26879630082512573158388650388376165383745047504491217334936997258236244881804962710523367755360737192089622310274378715391670229598040185042769251825933702531280535551 rfl
  have hInt17 : (38132114888727994122983194415519796797108106064439696034264993055081012898924929770005695127870024710632546996676759338097193947854343181620188374960832004758982233127 : Int) * 1099511627776 ≤ (1335747049137 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4508576044492754980581003008059811456086560383085484783467182484246985023359399423030022515285467236681450036235389438252404338364803746122820252174066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS004G007082P02AtanPositive.hi) = N3.frac (1335747049137) 1099511627776 := root129_rup_cert (1335747049137 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P02AtanValue.lo = N3.frac (1335747049135) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P02AtanValue.hi = N3.frac (1335747049137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1335747049135 : Int) * 1099511627776 = (1335747049135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P02AtanPositive.lo) = q11EdgeS004G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1335747049137 : Int) * 1099511627776 = (1335747049137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P02AtanPositive.hi) = q11EdgeS004G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P02 : EV := ⟨⟨((82480261755 : Rat) / 1099511627776), ((82480261759 : Rat) / 1099511627776)⟩, ⟨((1303129261085 : Rat) / 2199023255552), ((40722789409 : Rat) / 68719476736)⟩, ⟨((1335747049135 : Rat) / 1099511627776), ((1335747049137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P02AtU_exact : edge q11EdgeS004G007082P02U q11EdgeS004G007082Y = q11EdgeS004G007082P02 := by
  refine q11Edge082_exact q11EdgeS004G007082P02U q11EdgeS004G007082Y q11EdgeS004G007082P02LogArgument q11EdgeS004G007082P02AtanArgument q11EdgeS004G007082P02LogValue q11EdgeS004G007082P02AtanValue q11EdgeS004G007082P02
    q11EdgeS004G007082P02LogArgument_exact q11EdgeS004G007082P02AtanArgument_exact q11EdgeS004G007082P02LogValue_exact q11EdgeS004G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P02U = N3.frac (369576437841609411341) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (369576437841609411341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369576437841609411341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P02LogValue.lo = N3.frac (1303129261085) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082P02LogValue.hi = N3.frac (40722789409) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1303129261085 : Int) * (2199023255552 : Int) = (1303129261085 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) = N3.frac (1303129261085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (40722789409 : Int) * (68719476736 : Int) = (40722789409 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) = N3.frac (40722789409) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P02AtanValue.lo = N3.frac (1335747049135) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P02AtanValue.hi = N3.frac (1335747049137) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1303129261085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-895893994467 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-895893994467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (369576437841609411341 : Int) * (-895893994467 : Int) * (479386941727285979922657443840000 : Int) = (-331101311158804391386308981050247 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-331101311158804391386308981050247) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1335747049135 : Int) * (374521048224442171814576128 : Int) = (286767731002589024441328125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.lo) = N3.frac (286767731002589024441328125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331101311158804391386308981050247 : Int) * 374521048224442171814576128 + (286767731002589024441328125 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (35961384524509559898591018949753 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.lo)) = N3.frac (35961384524509559898591018949753) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((40722789409 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-27996687327 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-27996687327) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (369576437841609411341 : Int) * (-27996687327 : Int) * (14980841928977686872583045120000 : Int) = (-10346915973677989439774504775507 : Int) * 217999941800047045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-10346915973677989439774504775507) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1335747049137 : Int) * (374521048224442171814576128 : Int) = (286767731003018398747171875 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.hi) = N3.frac (286767731003018398747171875) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10346915973677989439774504775507 : Int) * 374521048224442171814576128 + (286767731003018398747171875 : Int) * 14980841928977686872583045120000) * (14980841928977686872583045120000 : Int) = (1123793266442746510112370224493 : Int) * 14980841928977686872583045120000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.hi)) = N3.frac (1123793266442746510112370224493) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (82480261755 : Int) * 479386941727285979922657443840000 ≤ (35961384524509559898591018949753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26682522410724111214970643939328 rfl
  have hInt80 : (35961384524509559898591018949753 : Int) * 1099511627776 < ((82480261755 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452704419316561868707686799900671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.lo))) = N3.frac (82480261755) 1099511627776 := root129_rdn_cert (82480261755 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14980841928977686872583045120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((82480261759 : Int)-1) * 14980841928977686872583045120000 < (1123793266442746510112370224493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12871033849785475115528453357567 rfl
  have hInt84 : (1123793266442746510112370224493 : Int) * 1099511627776 ≤ (82480261759 : Int) * 14980841928977686872583045120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2109808079192211757054591762432 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.hi))) = N3.frac (82480261759) 1099511627776 := root129_rup_cert (82480261759 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P02.g.lo = N3.frac (82480261755) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (82480261755 : Int) * 1099511627776 = (82480261755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.lo))) = q11EdgeS004G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P02.g.hi = N3.frac (82480261759) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82480261759 : Int) * 1099511627776 = (82480261759 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P02AtanValue.hi))) = q11EdgeS004G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P02.l.lo = N3.frac (1303129261085) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1303129261085 : Int) * 2199023255552 = (1303129261085 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.lo) = q11EdgeS004G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P02.l.hi = N3.frac (40722789409) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (40722789409 : Int) * 68719476736 = (40722789409 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P02LogValue.hi) = q11EdgeS004G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P02.a.lo = N3.frac (1335747049135) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1335747049135 : Int) * 1099511627776 = (1335747049135 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P02AtanValue.lo = q11EdgeS004G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P02.a.hi = N3.frac (1335747049137) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1335747049137 : Int) * 1099511627776 = (1335747049137 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P02AtanValue.hi = q11EdgeS004G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P02_exact : edge (q11EdgeS004G007082X - pinnedEdge 2) q11EdgeS004G007082Y = q11EdgeS004G007082P02 := by
  rw [q11EdgeS004G007082P02U_exact]
  exact q11EdgeS004G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
