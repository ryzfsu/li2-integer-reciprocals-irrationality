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
def q11EdgeS004G007082P08U : Rat := ((206076481491574127591 : Rat) / 217999941800047045000)
def q11EdgeS004G007082P08LogArgument : Rat := ((61346215182672435707741697458852747463281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082P08AtanArgument : Rat := ((206076481491574127591 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082P08U_exact : q11EdgeS004G007082X - pinnedEdge 8 = q11EdgeS004G007082P08U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (40 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (206076481491574127591 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 8) = N3.frac (206076481491574127591) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P08U = N3.frac (206076481491574127591) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (206076481491574127591 : Int) * 217999941800047045000 = (206076481491574127591 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 8) = q11EdgeS004G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P08LogArgument_exact : q11EdgeS004G007082P08U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P08LogArgument := by
  have hBridge1 : q11EdgeS004G007082P08U = N3.frac (206076481491574127591) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206076481491574127591 : Int) * (206076481491574127591 : Int) * (47523974624823898854523964213232025000000 : Int) = (42467516223947093970841697458852747463281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082P08U * q11EdgeS004G007082P08U) = N3.frac (42467516223947093970841697458852747463281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08U ^ 2) = (q11EdgeS004G007082P08U * q11EdgeS004G007082P08U) := pow_two q11EdgeS004G007082P08U
  have hBridge8 : (q11EdgeS004G007082P08U ^ 2) = N3.frac (42467516223947093970841697458852747463281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((42467516223947093970841697458852747463281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P08U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P08LogArgument = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 = (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082P08U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P08AtanArgument_exact : q11EdgeS004G007082P08U / q11EdgeS004G007082Y = q11EdgeS004G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P08U = N3.frac (206076481491574127591) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (206076481491574127591 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (206076481491574127591 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P08U / q11EdgeS004G007082Y) = N3.frac (206076481491574127591) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P08AtanArgument = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206076481491574127591 : Int) * 137399777870000000000 = (206076481491574127591 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P08U / q11EdgeS004G007082Y) = q11EdgeS004G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P08LogK : Int := 0
def q11EdgeS004G007082P08LogDown : Rat := ((1419302098485 : Rat) / 1099511627776)
def q11EdgeS004G007082P08LogUp : Rat := ((709651049243 : Rat) / 549755813888)
def q11EdgeS004G007082P08LogY : Rat := ((319790470709 : Rat) / 2518813726261)
theorem q11EdgeS004G007082P08LogK_exact : logRed q11EdgeS004G007082P08LogArgument = q11EdgeS004G007082P08LogK := by
  have hBridge1 : q11EdgeS004G007082P08LogArgument = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8335352017682231698076248041524230896879 : Int) * 61346215182672435707741697458852747463281 + (10759670304027139927944037588014999149230 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P08LogArgument.num = (61346215182672435707741697458852747463281 : Int) ∧ q11EdgeS004G007082P08LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (-8335352017682231698076248041524230896879) (10759670304027139927944037588014999149230) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 61346215182672435707741697458852747463281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (61346215182672435707741697458852747463281 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 61346215182672435707741697458852747463281 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 47523974624823898854523964213232025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (47523974624823898854523964213232025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 47523974624823898854523964213232025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61346215182672435707741697458852747463281 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (61346215182672435707741697458852747463281 : Int) * 3 ≤ (4 : Int) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6057252951278288294870764476369857610157 rfl
  have hBridge42 : (q11EdgeS004G007082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt45 : (2 : Int) * 47523974624823898854523964213232025000000 ≤ (61346215182672435707741697458852747463281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88990696298369509414177163950094192389843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 61346215182672435707741697458852747463281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G007082P08LogDown_exact : rdn (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK) = q11EdgeS004G007082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogArgument = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61346215182672435707741697458852747463281 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK) = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (47523974624823898854523964213232025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1419302098485 : Int) * 47523974624823898854523964213232025000000 ≤ (61346215182672435707741697458852747463281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36484757020530234371252058135964974693056 rfl
  have hInt18 : (61346215182672435707741697458852747463281 : Int) * 1099511627776 < ((1419302098485 : Int)+1) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11039217604293664483271906077267050306943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK)) = N3.frac (1419302098485) 1099511627776 := root129_rdn_cert (1419302098485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P08LogDown = N3.frac (1419302098485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419302098485 : Int) * 1099511627776 = (1419302098485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK)) = q11EdgeS004G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P08LogUp_exact : rup (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK) = q11EdgeS004G007082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogArgument = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61346215182672435707741697458852747463281 : Int) * 1 * (47523974624823898854523964213232025000000 : Int) = (61346215182672435707741697458852747463281 : Int) * 47523974624823898854523964213232025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK) = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (47523974624823898854523964213232025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1419302098486 : Int)-1) * 47523974624823898854523964213232025000000 < (61346215182672435707741697458852747463281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36484757020530234371252058135964974693055 rfl
  have hInt18 : (61346215182672435707741697458852747463281 : Int) * 1099511627776 ≤ (1419302098486 : Int) * 47523974624823898854523964213232025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11039217604293664483271906077267050306944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK)) = N3.frac (1419302098486) 1099511627776 := root129_rup_cert (1419302098486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P08LogUp = N3.frac (709651049243) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419302098486 : Int) * 549755813888 = (709651049243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P08LogArgument / pow2z q11EdgeS004G007082P08LogK)) = q11EdgeS004G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P08LogY_exact : logCoordinate q11EdgeS004G007082P08LogDown = q11EdgeS004G007082P08LogY := by
  have hBridge1 : q11EdgeS004G007082P08LogDown = N3.frac (1419302098485) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1419302098485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (319790470709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P08LogDown - (1 : Rat)) = N3.frac (319790470709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1419302098485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2518813726261 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P08LogDown + (1 : Rat)) = N3.frac (2518813726261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319790470709 : Int) * 1099511627776 * (2518813726261 : Int) = (319790470709 : Int) * 1099511627776 * (2518813726261 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P08LogDown - (1 : Rat)) / (q11EdgeS004G007082P08LogDown + (1 : Rat))) = N3.frac (319790470709) (2518813726261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P08LogDown = ((q11EdgeS004G007082P08LogDown - (1 : Rat)) / (q11EdgeS004G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P08LogDown = N3.frac (319790470709) (2518813726261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt23 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319790470709 : Int) * 2518813726261 = (319790470709 : Int) * 2518813726261 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P08LogDown = q11EdgeS004G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P08LogH0 : Rat := ((5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124 : Rat) / 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495)
def q11EdgeS004G007082P08LogH1 : Rat := ((269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509 : Rat) / 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095)
def q11EdgeS004G007082P08LogH2 : Rat := ((25576788613001610535475153030701722511383679856905921904013225373321035953824 : Rat) / 126410021986313306520656111133547817335878875733223381008457431916446837322695)
def q11EdgeS004G007082P08LogH3 : Rat := ((576505141156143813128104793134776260071270543733897 : Rat) / 3984918099035893793251540106139637600177462037769459)
def q11EdgeS004G007082P08LogH4 : Rat := ((70709041970015616334105460 : Rat) / 628097836172481560262971979)
def q11EdgeS004G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P08LogP1 : Rat := ((102265945156283786962681 : Rat) / 6344422587600823841040121)
def q11EdgeS004G007082P08LogP2 : Rat := ((10458323538708043348259126464486659707286707761 : Rat) / 40251697970059533265167071779188258587651131694641)
def q11EdgeS004G007082P08LogP3 : Rat := ((1069530341436188540020923598450287866327312404624399675035138260067241 : Rat) / 255373781790531932364961840673833974415916920673178547491833195790801691561)
def q11EdgeS004G007082P08LogP4 : Rat := ((109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121 : Rat) / 1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881)
def q11EdgeS004G007082P08LogP5 : Rat := ((11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401 : Rat) / 10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601)
def q11EdgeS004G007082P08LogP6 : Rat := ((1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081 : Rat) / 65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721)
theorem q11EdgeS004G007082P08LogH6_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 6 0 = q11EdgeS004G007082P08LogH6 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P08LogH5_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 5 1 = q11EdgeS004G007082P08LogH5 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6344422587600823841040121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH6)) = q11EdgeS004G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 5 0 q11EdgeS004G007082P08LogH6 q11EdgeS004G007082P08LogH5 q11EdgeS004G007082P08LogH6_exact hBridge32
theorem q11EdgeS004G007082P08LogH4_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 4 2 = q11EdgeS004G007082P08LogH4 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH4 = N3.frac (70709041970015616334105460) (628097836172481560262971979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69788648463609062251441331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (1 : Int) * (69788648463609062251441331 : Int) = (102265945156283786962681 : Int) * 6344422587600823841040121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH5) = N3.frac (102265945156283786962681) (69788648463609062251441331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69788648463609062251441331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (628097836172481560262971979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69788648463609062251441331 + (102265945156283786962681 : Int) * 9) * (628097836172481560262971979 : Int) = (70709041970015616334105460 : Int) * 9 * 69788648463609062251441331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH5)) = N3.frac (70709041970015616334105460) (628097836172481560262971979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628097836172481560262971979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (628097836172481560262971979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70709041970015616334105460 : Int) * 628097836172481560262971979 = (70709041970015616334105460 : Int) * 628097836172481560262971979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH5)) = q11EdgeS004G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 4 1 q11EdgeS004G007082P08LogH5 q11EdgeS004G007082P08LogH4 q11EdgeS004G007082P08LogH5_exact hBridge32
theorem q11EdgeS004G007082P08LogH3_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 3 3 = q11EdgeS004G007082P08LogH3 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH3 = N3.frac (576505141156143813128104793134776260071270543733897) (3984918099035893793251540106139637600177462037769459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH4 = N3.frac (70709041970015616334105460) (628097836172481560262971979) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628097836172481560262971979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (70709041970015616334105460 : Int) * (3984918099035893793251540106139637600177462037769459 : Int) = (7231127008158985520741920829113745760204538338260 : Int) * 6344422587600823841040121 * 628097836172481560262971979 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH4) = N3.frac (7231127008158985520741920829113745760204538338260) (3984918099035893793251540106139637600177462037769459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3984918099035893793251540106139637600177462037769459 + (7231127008158985520741920829113745760204538338260 : Int) * 7) * (3984918099035893793251540106139637600177462037769459 : Int) = (576505141156143813128104793134776260071270543733897 : Int) * 7 * 3984918099035893793251540106139637600177462037769459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH4)) = N3.frac (576505141156143813128104793134776260071270543733897) (3984918099035893793251540106139637600177462037769459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576505141156143813128104793134776260071270543733897 : Int) * 3984918099035893793251540106139637600177462037769459 = (576505141156143813128104793134776260071270543733897 : Int) * 3984918099035893793251540106139637600177462037769459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH4)) = q11EdgeS004G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 3 2 q11EdgeS004G007082P08LogH4 q11EdgeS004G007082P08LogH3 q11EdgeS004G007082P08LogH4_exact hBridge32
theorem q11EdgeS004G007082P08LogH2_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 2 4 = q11EdgeS004G007082P08LogH2 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH2 = N3.frac (25576788613001610535475153030701722511383679856905921904013225373321035953824) (126410021986313306520656111133547817335878875733223381008457431916446837322695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH3 = N3.frac (576505141156143813128104793134776260071270543733897) (3984918099035893793251540106139637600177462037769459) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3984918099035893793251540106139637600177462037769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25282004397262661304131222226709563467175775146644676201691486383289367464539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (576505141156143813128104793134776260071270543733897 : Int) * (25282004397262661304131222226709563467175775146644676201691486383289367464539 : Int) = (58956843147789846268786160798431808841580942052249140464347798006333697857 : Int) * 6344422587600823841040121 * 3984918099035893793251540106139637600177462037769459 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH3) = N3.frac (58956843147789846268786160798431808841580942052249140464347798006333697857) (25282004397262661304131222226709563467175775146644676201691486383289367464539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25282004397262661304131222226709563467175775146644676201691486383289367464539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126410021986313306520656111133547817335878875733223381008457431916446837322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25282004397262661304131222226709563467175775146644676201691486383289367464539 + (58956843147789846268786160798431808841580942052249140464347798006333697857 : Int) * 5) * (126410021986313306520656111133547817335878875733223381008457431916446837322695 : Int) = (25576788613001610535475153030701722511383679856905921904013225373321035953824 : Int) * 5 * 25282004397262661304131222226709563467175775146644676201691486383289367464539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH3)) = N3.frac (25576788613001610535475153030701722511383679856905921904013225373321035953824) (126410021986313306520656111133547817335878875733223381008457431916446837322695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126410021986313306520656111133547817335878875733223381008457431916446837322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126410021986313306520656111133547817335878875733223381008457431916446837322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25576788613001610535475153030701722511383679856905921904013225373321035953824 : Int) * 126410021986313306520656111133547817335878875733223381008457431916446837322695 = (25576788613001610535475153030701722511383679856905921904013225373321035953824 : Int) * 126410021986313306520656111133547817335878875733223381008457431916446837322695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH3)) = q11EdgeS004G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 2 3 q11EdgeS004G007082P08LogH3 q11EdgeS004G007082P08LogH2 q11EdgeS004G007082P08LogH3_exact hBridge32
theorem q11EdgeS004G007082P08LogH1_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 1 5 = q11EdgeS004G007082P08LogH1 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH1 = N3.frac (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509) (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH2 = N3.frac (25576788613001610535475153030701722511383679856905921904013225373321035953824) (126410021986313306520656111133547817335878875733223381008457431916446837322695) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126410021986313306520656111133547817335878875733223381008457431916446837322695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (25576788613001610535475153030701722511383679856905921904013225373321035953824 : Int) * (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) = (2615634461571086370716191506038873322223620503693383395240659814606218790088018431599804110727242144 : Int) * 6344422587600823841040121 * 126410021986313306520656111133547817335878875733223381008457431916446837322695 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH2) = N3.frac (2615634461571086370716191506038873322223620503693383395240659814606218790088018431599804110727242144) (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 + (2615634461571086370716191506038873322223620503693383395240659814606218790088018431599804110727242144 : Int) * 3) * (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) = (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509 : Int) * 3 * 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH2)) = N3.frac (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509) (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509 : Int) * 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 = (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509 : Int) * 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH2)) = q11EdgeS004G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 1 4 q11EdgeS004G007082P08LogH2 q11EdgeS004G007082P08LogH1 q11EdgeS004G007082P08LogH2_exact hBridge32
theorem q11EdgeS004G007082P08LogH0_exact : hsum (q11EdgeS004G007082P08LogY ^ 2) 0 6 = q11EdgeS004G007082P08LogH0 := by
  have hBridge1 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt2 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge6 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge8 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P08LogH0 = N3.frac (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124) (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P08LogH1 = N3.frac (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509) (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095) := rfl
  have hInt19 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102265945156283786962681 : Int) * (269948500724598720272078831599547797473089091204268986726805302661446390287853573835069314087966857509 : Int) * (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) = (27606538570122846852553122788956467604332955341335625469702537125349582965580541431513896326984082103047190894547071427621629 : Int) * 6344422587600823841040121 * 801998598789082901704087920280526772452596412101726809994693928540520514493296666210408529931718846095 := rfl
  have hBridge23 : ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH1) = N3.frac (27606538570122846852553122788956467604332955341335625469702537125349582965580541431513896326984082103047190894547071427621629) (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 + (27606538570122846852553122788956467604332955341335625469702537125349582965580541431513896326984082103047190894547071427621629 : Int) * 1) * (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) = (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124 : Int) * 1 * 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH1)) = N3.frac (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124) (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124 : Int) * 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 = (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124 : Int) * 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P08LogY ^ 2) * q11EdgeS004G007082P08LogH1)) = q11EdgeS004G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 0 5 q11EdgeS004G007082P08LogH1 q11EdgeS004G007082P08LogH0 q11EdgeS004G007082P08LogH1_exact hBridge32
theorem q11EdgeS004G007082P08LogP0_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P08LogP0 := by
  have hBridge1 : q11EdgeS004G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P08LogP1_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P08LogP1 := by
  have hBridge1 : q11EdgeS004G007082P08LogP1 = N3.frac (102265945156283786962681) (6344422587600823841040121) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (102265945156283786962681 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 1 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP0 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102265945156283786962681 : Int) * 6344422587600823841040121 = (102265945156283786962681 : Int) * 6344422587600823841040121 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP0 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 0 q11EdgeS004G007082P08LogP0 q11EdgeS004G007082P08LogP1 q11EdgeS004G007082P08LogP0_exact hBridge19
theorem q11EdgeS004G007082P08LogP2_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P08LogP2 := by
  have hBridge1 : q11EdgeS004G007082P08LogP2 = N3.frac (10458323538708043348259126464486659707286707761) (40251697970059533265167071779188258587651131694641) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP1 = N3.frac (102265945156283786962681) (6344422587600823841040121) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40251697970059533265167071779188258587651131694641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102265945156283786962681 : Int) * (102265945156283786962681 : Int) * (40251697970059533265167071779188258587651131694641 : Int) = (10458323538708043348259126464486659707286707761 : Int) * 6344422587600823841040121 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP1 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (10458323538708043348259126464486659707286707761) (40251697970059533265167071779188258587651131694641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40251697970059533265167071779188258587651131694641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40251697970059533265167071779188258587651131694641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10458323538708043348259126464486659707286707761 : Int) * 40251697970059533265167071779188258587651131694641 = (10458323538708043348259126464486659707286707761 : Int) * 40251697970059533265167071779188258587651131694641 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP1 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 1 q11EdgeS004G007082P08LogP1 q11EdgeS004G007082P08LogP2 q11EdgeS004G007082P08LogP1_exact hBridge19
theorem q11EdgeS004G007082P08LogP3_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P08LogP3 := by
  have hBridge1 : q11EdgeS004G007082P08LogP3 = N3.frac (1069530341436188540020923598450287866327312404624399675035138260067241) (255373781790531932364961840673833974415916920673178547491833195790801691561) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP2 = N3.frac (10458323538708043348259126464486659707286707761) (40251697970059533265167071779188258587651131694641) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (40251697970059533265167071779188258587651131694641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255373781790531932364961840673833974415916920673178547491833195790801691561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10458323538708043348259126464486659707286707761 : Int) * (102265945156283786962681 : Int) * (255373781790531932364961840673833974415916920673178547491833195790801691561 : Int) = (1069530341436188540020923598450287866327312404624399675035138260067241 : Int) * 40251697970059533265167071779188258587651131694641 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP2 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (1069530341436188540020923598450287866327312404624399675035138260067241) (255373781790531932364961840673833974415916920673178547491833195790801691561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255373781790531932364961840673833974415916920673178547491833195790801691561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255373781790531932364961840673833974415916920673178547491833195790801691561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1069530341436188540020923598450287866327312404624399675035138260067241 : Int) * 255373781790531932364961840673833974415916920673178547491833195790801691561 = (1069530341436188540020923598450287866327312404624399675035138260067241 : Int) * 255373781790531932364961840673833974415916920673178547491833195790801691561 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP2 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 2 q11EdgeS004G007082P08LogP2 q11EdgeS004G007082P08LogP3 q11EdgeS004G007082P08LogP2_exact hBridge19
theorem q11EdgeS004G007082P08LogP4_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P08LogP4 := by
  have hBridge1 : q11EdgeS004G007082P08LogP4 = N3.frac (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121) (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP3 = N3.frac (1069530341436188540020923598450287866327312404624399675035138260067241) (255373781790531932364961840673833974415916920673178547491833195790801691561) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (255373781790531932364961840673833974415916920673178547491833195790801691561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1069530341436188540020923598450287866327312404624399675035138260067241 : Int) * (102265945156283786962681 : Int) * (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 : Int) = (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121 : Int) * 255373781790531932364961840673833974415916920673178547491833195790801691561 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP3 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121) (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121 : Int) * 1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 = (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121 : Int) * 1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP3 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 3 q11EdgeS004G007082P08LogP3 q11EdgeS004G007082P08LogP4 q11EdgeS004G007082P08LogP3_exact hBridge19
theorem q11EdgeS004G007082P08LogP5_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P08LogP5 := by
  have hBridge1 : q11EdgeS004G007082P08LogP5 = N3.frac (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401) (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP4 = N3.frac (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121) (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109376531240294730274546832636733103250433753588352474068469844559314958287007973394217633121 : Int) * (102265945156283786962681 : Int) * (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 : Int) = (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401 : Int) * 1620199189472894750917349333900054085762821034548943050494331168768728312107670032748300060468118881 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP4 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401) (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401 : Int) * 10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 = (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401 : Int) * 10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP4 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 4 q11EdgeS004G007082P08LogP4 q11EdgeS004G007082P08LogP5 q11EdgeS004G007082P08LogP4_exact hBridge19
theorem q11EdgeS004G007082P08LogP6_exact : (q11EdgeS004G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P08LogP6 := by
  have hBridge1 : q11EdgeS004G007082P08LogP6 = N3.frac (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081) (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721) := rfl
  have hBridge2 : q11EdgeS004G007082P08LogP5 = N3.frac (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401) (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601) := rfl
  have hBridge3 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hInt4 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge8 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge10 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge9.trans hBridge8
  have hInt11 : (10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11185494345204541177121885960445522190896210907679560476909689845937491385126313299426087839713089392227701376557401 : Int) * (102265945156283786962681 : Int) * (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 : Int) = (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081 : Int) * 10279228334104380382262965485480650052869453874972187265481095991409828028276816977699491852733900479952447137853083318624601 * 6344422587600823841040121 := rfl
  have hBridge15 : (q11EdgeS004G007082P08LogP5 * (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081) (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081 : Int) * 65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 = (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081 : Int) * 65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 := rfl
  have hBridge19 : (q11EdgeS004G007082P08LogP5 * (q11EdgeS004G007082P08LogY ^ 2)) = q11EdgeS004G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08LogY ^ 2) 5 q11EdgeS004G007082P08LogP5 q11EdgeS004G007082P08LogP6 q11EdgeS004G007082P08LogP5_exact hBridge19
def q11EdgeS004G007082P08LogPositive : QI := ⟨((35088049975 : Rat) / 137438953472), ((70176099953 : Rat) / 274877906944)⟩
theorem q11EdgeS004G007082P08LogPositive_exact : logPos q11EdgeS004G007082P08LogArgument q11EdgeS004G007082P08LogK = q11EdgeS004G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P08LogArgument q11EdgeS004G007082P08LogK q11EdgeS004G007082P08LogDown q11EdgeS004G007082P08LogUp q11EdgeS004G007082P08LogY q11EdgeS004G007082P08LogH0 q11EdgeS004G007082P08LogP6 q11EdgeS004G007082P08LogPositive
    q11EdgeS004G007082P08LogDown_exact q11EdgeS004G007082P08LogUp_exact q11EdgeS004G007082P08LogY_exact q11EdgeS004G007082P08LogH0_exact q11EdgeS004G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08LogDown = N3.frac (1419302098485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P08LogUp = N3.frac (709651049243) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082P08LogY = N3.frac (319790470709) (2518813726261) := rfl
  have hBridge7 : q11EdgeS004G007082P08LogH0 = N3.frac (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124) (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495) := rfl
  have hBridge8 : q11EdgeS004G007082P08LogP6 = N3.frac (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081) (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1419302098485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419302098484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2518813726261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2518813726260 rfl
  have hInt15 : (0 : Int) * 2518813726261 ≤ (319790470709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319790470709 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (319790470709 : Int) * (5115824563951791136072721038101878243774712623452568321882845052873214456962604945392762363430264819679508524131823314146799124 : Int) * (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) = (1635991945370807960588349330429046767473721598805101096389897244610437244089975257897962717083143714581833037453893663197425270589628858916 : Int) * 2518813726261 * 5088218025381668289220167915312921776170379668111232696413142515747864873997024403961248467103280737576461333237276242719177495 := rfl
  have hBridge21 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0) = N3.frac (1635991945370807960588349330429046767473721598805101096389897244610437244089975257897962717083143714581833037453893663197425270589628858916) (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1635991945370807960588349330429046767473721598805101096389897244610437244089975257897962717083143714581833037453893663197425270589628858916 : Int) * (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) = (3271983890741615921176698660858093534947443197610202192779794489220874488179950515795925434166287429163666074907787326394850541179257717832 : Int) * 1 * 12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) = N3.frac (3271983890741615921176698660858093534947443197610202192779794489220874488179950515795925434166287429163666074907787326394850541179257717832) (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (164266372680063044232224694044290809020396064360422005069984677129373979569336232555829554878476394442639491881420226918232821550127681496782692966275221331410181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319790470709 : Int) * (1143895151252610037088001569216551774162018158421088331316633510714980836110066377518751305362512663729369968048064214413903063485841352081 : Int) * (164266372680063044232224694044290809020396064360422005069984677129373979569336232555829554878476394442639491881420226918232821550127681496782692966275221331410181 : Int) = (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 2518813726261 * 65215768425998218763493890435873741787221393660913066393416329509351068848112035255151818907025350118290516057218914102145354503069650165738978616721 := rfl
  have hBridge31 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) = N3.frac (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429) (164266372680063044232224694044290809020396064360422005069984677129373979569336232555829554878476394442639491881420226918232821550127681496782692966275221331410181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2518813726261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (319790470709 : Int) * (319790470709 : Int) * (6344422587600823841040121 : Int) = (102265945156283786962681 : Int) * 2518813726261 * 2518813726261 := rfl
  have hBridge36 : (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) = N3.frac (102265945156283786962681) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082P08LogY ^ 2) = (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogY) := pow_two q11EdgeS004G007082P08LogY
  have hBridge38 : (q11EdgeS004G007082P08LogY ^ 2) = N3.frac (102265945156283786962681) (6344422587600823841040121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6344422587600823841040121 - (102265945156283786962681 : Int) * 1) * (6344422587600823841040121 : Int) = (6242156642444540054077440 : Int) * 1 * 6344422587600823841040121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2)) = N3.frac (6242156642444540054077440) (6344422587600823841040121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (164266372680063044232224694044290809020396064360422005069984677129373979569336232555829554878476394442639491881420226918232821550127681496782692966275221331410181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6344422587600823841040121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (161618557906130468793549608930283316148552459983228040630666384046212886768290996993503651256320772523314864546956709959147955861863244350706512363305658314915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6242156642444540054077440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 6344422587600823841040121 * (161618557906130468793549608930283316148552459983228040630666384046212886768290996993503651256320772523314864546956709959147955861863244350706512363305658314915840 : Int) = (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 164266372680063044232224694044290809020396064360422005069984677129373979569336232555829554878476394442639491881420226918232821550127681496782692966275221331410181 * (6242156642444540054077440 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))) = N3.frac (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429) (161618557906130468793549608930283316148552459983228040630666384046212886768290996993503651256320772523314864546956709959147955861863244350706512363305658314915840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (161618557906130468793549608930283316148552459983228040630666384046212886768290996993503651256320772523314864546956709959147955861863244350706512363305658314915840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * (80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 : Int) = (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 1 * 161618557906130468793549608930283316148552459983228040630666384046212886768290996993503651256320772523314864546956709959147955861863244350706512363305658314915840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2)))) = N3.frac (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429) (80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G007082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G007082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G007082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((709651049243 : Int) * 1099511627776 - (1419302098485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1419302098485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1419302098485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1419302098485 : Int) = (1 : Int) * 1099511627776 * (1419302098485 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) / q11EdgeS004G007082P08LogDown) = N3.frac (1) (1419302098485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3271983890741615921176698660858093534947443197610202192779794489220874488179950515795925434166287429163666074907787326394850541179257717832 : Int) * 80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 - (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195) * (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) = (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131 : Int) * 12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 * 80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) = N3.frac (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131) (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131 : Int) * 1 + (0 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) * (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) = (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogK : Rat) * L2.lo)) = N3.frac (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131) (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3271983890741615921176698660858093534947443197610202192779794489220874488179950515795925434166287429163666074907787326394850541179257717832 : Int) * 80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 + (365806768860814914725189969475891736213140850910885169703813576112786916717552511399955975415786120616988653470098745063680363226034316338879986695429 : Int) * 12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195) * (888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120 : Int) = (226935955310293963612100836013688579462067584737674329295544854302711520466094498878947121511974279305824469759203417268959401130770924122692536542148521638059831 : Int) * 12816273404539987380291312204601456780878924606250366503882446069223723396427158283967784780470088831352951053173767822989700937186001696195 * 80809278953065234396774804465141658074276229991614020315333192023106443384145498496751825628160386261657432273478354979573977930931622175353256181652829157457920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) = N3.frac (226935955310293963612100836013688579462067584737674329295544854302711520466094498878947121511974279305824469759203417268959401130770924122692536542148521638059831) (888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1419302098485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((226935955310293963612100836013688579462067584737674329295544854302711520466094498878947121511974279305824469759203417268959401130770924122692536542148521638059831 : Int) * 1419302098485 + (1 : Int) * 888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120) * (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) = (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941 : Int) * 888902068483717578364522849116558238817038529907754223468665112254170877225600483464270081909764248878231755008261904775313757240247843928885817998181120732037120 * 1419302098485 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) / q11EdgeS004G007082P08LogDown)) = N3.frac (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941) (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941 : Int) * 1 + (0 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) * (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Int) = (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) / q11EdgeS004G007082P08LogDown)) + ((q11EdgeS004G007082P08LogK : Rat) * L2.hi)) = N3.frac (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941) (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (280704399800 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 ≤ (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191291561096370589413994247437783169270585474720630607003720917635410493435815957666867423279463866093819255126340961773371163251653963458225012552299437312966656 rfl
  have hInt114 : (75645318434082071565720969296578133377865988846995076858501793523075873930537728903720322087058415948892391701876555630872409579789985377239927194231053976920131 : Int) * 1099511627776 < ((280704399800 : Int)+1) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105009128398201936707513368934402910335094035248620800819167453115979798972717536821222604023790883532257996543079673151733422495095317851403593447094269597712383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogK : Rat) * L2.lo))) = N3.frac (280704399800) 1099511627776 := root129_rdn_cert (280704399800 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((280704399812 : Int)-1) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 < (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111054758750847737821541286546139638636798754766080303410273111476154781464373754547945320311616183758242408456247646147394143174633686833181457428263081686859775 rfl
  have hInt118 : (75645318436973419598597286358236735355847007696298629755489628772585030888717791609846391617286528981762519641000253174939894347146433935894976083736388123434941 : Int) * 1099511627776 ≤ (280704399812 : Int) * 296300689494572526121507616372186079605679509969251407822888370751390292408533494488090027303254749626077251669420634925104585746749281309628605999393706910679040 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185245930743724788299966329826046440968880755203171104412615259275235510944159739940144706991638565867834843213172988777710442572115594476447148571130625223819264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) / q11EdgeS004G007082P08LogDown)) + ((q11EdgeS004G007082P08LogK : Rat) * L2.hi))) = N3.frac (280704399812) 1099511627776 := root129_rup_cert (280704399812 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082P08LogPositive.lo = N3.frac (35088049975) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G007082P08LogPositive.hi = N3.frac (70176099953) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (280704399800 : Int) * 137438953472 = (35088049975 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogK : Rat) * L2.lo))) = q11EdgeS004G007082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (280704399812 : Int) * 274877906944 = (70176099953 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082P08LogY * q11EdgeS004G007082P08LogP6) / ((1 : Rat) - (q11EdgeS004G007082P08LogY ^ 2))))) + ((q11EdgeS004G007082P08LogUp - q11EdgeS004G007082P08LogDown) / q11EdgeS004G007082P08LogDown)) + ((q11EdgeS004G007082P08LogK : Rat) * L2.hi))) = q11EdgeS004G007082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082P08LogValue : QI := ⟨((35088049975 : Rat) / 137438953472), ((70176099953 : Rat) / 274877906944)⟩
theorem q11EdgeS004G007082P08LogValue_exact : logI q11EdgeS004G007082P08LogArgument = q11EdgeS004G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P08LogArgument q11EdgeS004G007082P08LogK q11EdgeS004G007082P08LogPositive q11EdgeS004G007082P08LogValue q11EdgeS004G007082P08LogK_exact q11EdgeS004G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08LogArgument = N3.frac (61346215182672435707741697458852747463281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (61346215182672435707741697458852747463281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61346215182672435707741697458852747463280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P08LogPositive.lo = N3.frac (35088049975) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G007082P08LogPositive.hi = N3.frac (70176099953) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G007082P08LogValue.lo = N3.frac (35088049975) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G007082P08LogValue.hi = N3.frac (70176099953) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35088049975 : Int) * 137438953472 = (35088049975 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G007082P08LogPositive.lo = q11EdgeS004G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70176099953 : Int) * 274877906944 = (70176099953 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G007082P08LogPositive.hi = q11EdgeS004G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P08AtanMagnitude : Rat := ((206076481491574127591 : Rat) / 137399777870000000000)
def q11EdgeS004G007082P08AtanReduced : Rat := ((137399777870000000000 : Rat) / 206076481491574127591)
def q11EdgeS004G007082P08AtanRatio : Rat := ((-68630332994722382773 : Rat) / 1236505259576296510364)
def q11EdgeS004G007082P08AtanDown : Rat := ((-7628338877 : Rat) / 137438953472)
def q11EdgeS004G007082P08AtanUp : Rat := ((-61026711015 : Rat) / 1099511627776)
def q11EdgeS004G007082P08AtanIndex : Nat := 3
theorem q11EdgeS004G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P08AtanArgument = q11EdgeS004G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P08AtanArgument = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (206076481491574127591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206076481491574127591 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P08AtanMagnitude = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206076481491574127591 : Int) * 137399777870000000000 = (206076481491574127591 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082P08AtanArgument = q11EdgeS004G007082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P08AtanMagnitude = q11EdgeS004G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P08AtanMagnitude = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (206076481491574127591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68676703621574127590 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (206076481491574127591 : Int) = (137399777870000000000 : Int) * 1 * (206076481491574127591 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P08AtanMagnitude) = N3.frac (137399777870000000000) (206076481491574127591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P08AtanReduced = N3.frac (137399777870000000000) (206076481491574127591) := rfl
  have hInt14 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 206076481491574127591 = (137399777870000000000 : Int) * 206076481491574127591 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P08AtanMagnitude) = q11EdgeS004G007082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P08AtanIndex_exact : atIdx q11EdgeS004G007082P08AtanReduced = q11EdgeS004G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P08AtanReduced = N3.frac (137399777870000000000) (206076481491574127591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (206076481491574127591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206076481491574127590 rfl
  have hInt12 : (1 : Int) * 206076481491574127591 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 893121741468425872409 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (206076481491574127591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206076481491574127590 rfl
  have hInt24 : (3 : Int) * 206076481491574127591 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480968778485277617227 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (206076481491574127591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206076481491574127590 rfl
  have hInt36 : (5 : Int) * 206076481491574127591 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68815815502129362045 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G007082P08AtanIndex]
theorem q11EdgeS004G007082P08AtanRatio_exact : (q11EdgeS004G007082P08AtanReduced - (q11EdgeS004G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P08AtanReduced * ((q11EdgeS004G007082P08AtanIndex : Rat) / 4)) = q11EdgeS004G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P08AtanReduced = N3.frac (137399777870000000000) (206076481491574127591) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G007082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G007082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824305925966296510364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (3 : Int) * 206076481491574127591) * (824305925966296510364 : Int) = (-68630332994722382773 : Int) * 206076481491574127591 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082P08AtanReduced - ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-68630332994722382773) (824305925966296510364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (3 : Int) * (206076481491574127591 : Int) = (103049833402500000000 : Int) * 206076481491574127591 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082P08AtanReduced * ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (103049833402500000000) (206076481491574127591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 206076481491574127591 + (103049833402500000000 : Int) * 1) * (206076481491574127591 : Int) = (309126314894074127591 : Int) * 1 * 206076481491574127591 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P08AtanReduced * ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (309126314894074127591) (206076481491574127591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (824305925966296510364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206076481491574127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236505259576296510364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309126314894074127591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-68630332994722382773 : Int) * 206076481491574127591 * (1236505259576296510364 : Int) = (-68630332994722382773 : Int) * 824305925966296510364 * (309126314894074127591 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P08AtanReduced - ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P08AtanReduced * ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-68630332994722382773) (1236505259576296510364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P08AtanRatio = N3.frac (-68630332994722382773) (1236505259576296510364) := rfl
  have hInt35 : (1236505259576296510364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1236505259576296510364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-68630332994722382773 : Int) * 1236505259576296510364 = (-68630332994722382773 : Int) * 1236505259576296510364 := rfl
  have hBridge38 : ((q11EdgeS004G007082P08AtanReduced - ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P08AtanReduced * ((q11EdgeS004G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P08AtanDown_exact : rdn q11EdgeS004G007082P08AtanRatio = q11EdgeS004G007082P08AtanDown := by
  have hBridge1 : q11EdgeS004G007082P08AtanRatio = N3.frac (-68630332994722382773) (1236505259576296510364) := rfl
  have hInt2 : 0 < (1236505259576296510364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-61026711016 : Int) * 1236505259576296510364 ≤ (-68630332994722382773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90585841550506266976 rfl
  have hInt4 : (-68630332994722382773 : Int) * 1099511627776 < ((-61026711016 : Int)+1) * 1236505259576296510364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145919418025790243387 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P08AtanRatio) = N3.frac (-61026711016) 1099511627776 := root129_rdn_cert (-61026711016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61026711016 : Int) * 137438953472 = (-7628338877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P08AtanRatio) = q11EdgeS004G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P08AtanUp_exact : rup q11EdgeS004G007082P08AtanRatio = q11EdgeS004G007082P08AtanUp := by
  have hBridge1 : q11EdgeS004G007082P08AtanRatio = N3.frac (-68630332994722382773) (1236505259576296510364) := rfl
  have hInt2 : 0 < (1236505259576296510364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-61026711015 : Int)-1) * 1236505259576296510364 < (-68630332994722382773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90585841550506266975 rfl
  have hInt4 : (-68630332994722382773 : Int) * 1099511627776 ≤ (-61026711015 : Int) * 1236505259576296510364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145919418025790243388 rfl
  have hBridge5 : (rup q11EdgeS004G007082P08AtanRatio) = N3.frac (-61026711015) 1099511627776 := root129_rup_cert (-61026711015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P08AtanUp = N3.frac (-61026711015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61026711015 : Int) * 1099511627776 = (-61026711015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P08AtanRatio) = q11EdgeS004G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P08AtanH0 : Rat := ((8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G007082P08AtanH1 : Rat := ((146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G007082P08AtanH2 : Rat := ((4660557421427860580062334382222897987844199761205579611350125887715197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G007082P08AtanH3 : Rat := ((35239954760616175248427373382384426862327663855 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G007082P08AtanH4 : Rat := ((207260401260063242812463 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P08AtanP1 : Rat := ((58191554022349621129 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G007082P08AtanP2 : Rat := ((3386256959536034370114994496609843234641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G007082P08AtanP3 : Rat := ((197051554794398519085472540254366796681296493340310198329689 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G007082P08AtanP4 : Rat := ((11466736196006227913417496334728146027504984875847652469525011842709397782398881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G007082P08AtanP5 : Rat := ((667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G007082P08AtanP6 : Rat := ((38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G007082P08AtanH6_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 6 0 = q11EdgeS004G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P08AtanH5_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 5 1 = q11EdgeS004G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-58191554022349621129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH6)) = q11EdgeS004G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 5 0 q11EdgeS004G007082P08AtanH6 q11EdgeS004G007082P08AtanH5 q11EdgeS004G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_770c6196a70d461b : q11EdgeS004G007082P08AtanH4 = N3.frac (207260401260063242812463) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanH4_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 4 2 = q11EdgeS004G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH4 = N3.frac (207260401260063242812463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_770c6196a70d461b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-58191554022349621129 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-58191554022349621129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH5) = N3.frac (-58191554022349621129) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-58191554022349621129 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207260401260063242812463 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH5)) = N3.frac (207260401260063242812463) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207260401260063242812463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207260401260063242812463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH5)) = q11EdgeS004G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 4 1 q11EdgeS004G007082P08AtanH5 q11EdgeS004G007082P08AtanH4 q11EdgeS004G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bfc14ffb5938c2d5 : q11EdgeS004G007082P08AtanH3 = N3.frac (35239954760616175248427373382384426862327663855) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanH3_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 3 3 = q11EdgeS004G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH3 = N3.frac (35239954760616175248427373382384426862327663855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bfc14ffb5938c2d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH4 = N3.frac (207260401260063242812463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_770c6196a70d461b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-58191554022349621129 : Int) * (207260401260063242812463 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-12060804836618829680743480212939680449330727 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH4) = N3.frac (-12060804836618829680743480212939680449330727) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-12060804836618829680743480212939680449330727 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35239954760616175248427373382384426862327663855 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH4)) = N3.frac (35239954760616175248427373382384426862327663855) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35239954760616175248427373382384426862327663855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35239954760616175248427373382384426862327663855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH4)) = q11EdgeS004G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 3 2 q11EdgeS004G007082P08AtanH4 q11EdgeS004G007082P08AtanH3 q11EdgeS004G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00cdfc3c43258685 : q11EdgeS004G007082P08AtanH2 = N3.frac (4660557421427860580062334382222897987844199761205579611350125887715197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanH2_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 2 4 = q11EdgeS004G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH2 = N3.frac (4660557421427860580062334382222897987844199761205579611350125887715197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_00cdfc3c43258685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH3 = N3.frac (35239954760616175248427373382384426862327663855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bfc14ffb5938c2d5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58191554022349621129 : Int) * (35239954760616175248427373382384426862327663855 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2050667731197552872745196320650605272687101999914914200214917592295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH3) = N3.frac (-2050667731197552872745196320650605272687101999914914200214917592295) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2050667731197552872745196320650605272687101999914914200214917592295 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4660557421427860580062334382222897987844199761205579611350125887715197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH3)) = N3.frac (4660557421427860580062334382222897987844199761205579611350125887715197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4660557421427860580062334382222897987844199761205579611350125887715197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4660557421427860580062334382222897987844199761205579611350125887715197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH3)) = q11EdgeS004G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 2 3 q11EdgeS004G007082P08AtanH3 q11EdgeS004G007082P08AtanH2 q11EdgeS004G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d8d7fd04551dfbc : q11EdgeS004G007082P08AtanH1 = N3.frac (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanH1_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 1 5 = q11EdgeS004G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH1 = N3.frac (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6d8d7fd04551dfbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH2 = N3.frac (4660557421427860580062334382222897987844199761205579611350125887715197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_00cdfc3c43258685
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58191554022349621129 : Int) * (4660557421427860580062334382222897987844199761205579611350125887715197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-271205078963281798668030524738607752942119136847715903198316840096299204603027448405597413 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH2) = N3.frac (-271205078963281798668030524738607752942119136847715903198316840096299204603027448405597413) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-271205078963281798668030524738607752942119136847715903198316840096299204603027448405597413 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH2)) = N3.frac (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH2)) = q11EdgeS004G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 1 4 q11EdgeS004G007082P08AtanH2 q11EdgeS004G007082P08AtanH1 q11EdgeS004G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b2733b71eb97cc5 : q11EdgeS004G007082P08AtanH0 = N3.frac (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanH0_exact : hsum (-q11EdgeS004G007082P08AtanDown ^ 2) 0 6 = q11EdgeS004G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge8 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (-58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P08AtanH0 = N3.frac (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7b2733b71eb97cc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P08AtanH1 = N3.frac (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6d8d7fd04551dfbc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58191554022349621129 : Int) * (146777329462682432553835392607313378247960755530912057189598071847673100872062841029208400667 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-8541200896683893462625231667641994165843055173772860348176060162225246449328506709879800222349530695691480893043 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH1) = N3.frac (-8541200896683893462625231667641994165843055173772860348176060162225246449328506709879800222349530695691480893043) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-8541200896683893462625231667641994165843055173772860348176060162225246449328506709879800222349530695691480893043 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH1)) = N3.frac (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P08AtanDown ^ 2)) * q11EdgeS004G007082P08AtanH1)) = q11EdgeS004G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P08AtanDown ^ 2) 0 5 q11EdgeS004G007082P08AtanH1 q11EdgeS004G007082P08AtanH0 q11EdgeS004G007082P08AtanH1_exact hBridge33
theorem q11EdgeS004G007082P08AtanP0_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d39f74b5981cf553 : q11EdgeS004G007082P08AtanP1 = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP1_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP1 = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d39f74b5981cf553
  have hBridge2 : q11EdgeS004G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP0 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58191554022349621129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (58191554022349621129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP0 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 0 q11EdgeS004G007082P08AtanP0 q11EdgeS004G007082P08AtanP1 q11EdgeS004G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d40425bf54630f7 : q11EdgeS004G007082P08AtanP2 = N3.frac (3386256959536034370114994496609843234641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP2_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP2 = N3.frac (3386256959536034370114994496609843234641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d40425bf54630f7
  have hBridge2 : q11EdgeS004G007082P08AtanP1 = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d39f74b5981cf553
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58191554022349621129 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3386256959536034370114994496609843234641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP1 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (3386256959536034370114994496609843234641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3386256959536034370114994496609843234641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3386256959536034370114994496609843234641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP1 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 1 q11EdgeS004G007082P08AtanP1 q11EdgeS004G007082P08AtanP2 q11EdgeS004G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd00fd10106dfbd7 : q11EdgeS004G007082P08AtanP3 = N3.frac (197051554794398519085472540254366796681296493340310198329689) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP3_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP3 = N3.frac (197051554794398519085472540254366796681296493340310198329689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fd00fd10106dfbd7
  have hBridge2 : q11EdgeS004G007082P08AtanP2 = N3.frac (3386256959536034370114994496609843234641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d40425bf54630f7
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3386256959536034370114994496609843234641 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (197051554794398519085472540254366796681296493340310198329689 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP2 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (197051554794398519085472540254366796681296493340310198329689) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197051554794398519085472540254366796681296493340310198329689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (197051554794398519085472540254366796681296493340310198329689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP2 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 2 q11EdgeS004G007082P08AtanP2 q11EdgeS004G007082P08AtanP3 q11EdgeS004G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98d7e1ccae57b472 : q11EdgeS004G007082P08AtanP4 = N3.frac (11466736196006227913417496334728146027504984875847652469525011842709397782398881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP4_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP4 = N3.frac (11466736196006227913417496334728146027504984875847652469525011842709397782398881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98d7e1ccae57b472
  have hBridge2 : q11EdgeS004G007082P08AtanP3 = N3.frac (197051554794398519085472540254366796681296493340310198329689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fd00fd10106dfbd7
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197051554794398519085472540254366796681296493340310198329689 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (11466736196006227913417496334728146027504984875847652469525011842709397782398881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP3 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (11466736196006227913417496334728146027504984875847652469525011842709397782398881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11466736196006227913417496334728146027504984875847652469525011842709397782398881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (11466736196006227913417496334728146027504984875847652469525011842709397782398881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP3 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 3 q11EdgeS004G007082P08AtanP3 q11EdgeS004G007082P08AtanP4 q11EdgeS004G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d13ddacf1311f985 : q11EdgeS004G007082P08AtanP5 = N3.frac (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP5_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP5 = N3.frac (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d13ddacf1311f985
  have hBridge2 : q11EdgeS004G007082P08AtanP4 = N3.frac (11466736196006227913417496334728146027504984875847652469525011842709397782398881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98d7e1ccae57b472
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11466736196006227913417496334728146027504984875847652469525011842709397782398881 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP4 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP4 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 4 q11EdgeS004G007082P08AtanP4 q11EdgeS004G007082P08AtanP5 q11EdgeS004G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_439d35b2108d5a6c : q11EdgeS004G007082P08AtanP6 = N3.frac (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanP6_exact : (q11EdgeS004G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P08AtanP6 = N3.frac (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_439d35b2108d5a6c
  have hBridge2 : q11EdgeS004G007082P08AtanP5 = N3.frac (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d13ddacf1311f985
  have hBridge3 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7628338877 : Int) * (-7628338877 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (58191554022349621129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P08AtanDown ^ 2) = (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanDown) := pow_two q11EdgeS004G007082P08AtanDown
  have hBridge10 : (q11EdgeS004G007082P08AtanDown ^ 2) = N3.frac (58191554022349621129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (667267198809928205526871439296440243560362041599394789587668216413608660635737914535441775103556649 : Int) * (58191554022349621129 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P08AtanP5 * (q11EdgeS004G007082P08AtanDown ^ 2)) = N3.frac (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P08AtanP5 * (q11EdgeS004G007082P08AtanDown ^ 2)) = q11EdgeS004G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P08AtanDown ^ 2) 5 q11EdgeS004G007082P08AtanP5 q11EdgeS004G007082P08AtanP6 q11EdgeS004G007082P08AtanP5_exact hBridge19
def q11EdgeS004G007082P08AtanSeries : QI := ⟨((-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333 : Rat) / (45045 * 2 ^ 481)), ((-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G007082P08AtanShifted : QI := ⟨((15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G007082P08AtanPositive : QI := ⟨((26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G007082P08AtanValue : QI := ⟨((1080536034155 : Rat) / 1099511627776), ((1080536034157 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0f5e01faebd74123 : q11EdgeS004G007082P08AtanSeries.lo = N3.frac (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e612608cb48bf8a9 : q11EdgeS004G007082P08AtanSeries.hi = N3.frac (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanSeries_exact : atser q11EdgeS004G007082P08AtanRatio = q11EdgeS004G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P08AtanRatio q11EdgeS004G007082P08AtanDown q11EdgeS004G007082P08AtanUp q11EdgeS004G007082P08AtanH0 q11EdgeS004G007082P08AtanP6 q11EdgeS004G007082P08AtanSeries
    q11EdgeS004G007082P08AtanDown_exact q11EdgeS004G007082P08AtanUp_exact q11EdgeS004G007082P08AtanH0_exact q11EdgeS004G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08AtanDown = N3.frac (-7628338877) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G007082P08AtanUp = N3.frac (-61026711015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P08AtanH0 = N3.frac (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7b2733b71eb97cc5
  have hBridge7 : q11EdgeS004G007082P08AtanP6 = N3.frac (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_439d35b2108d5a6c
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7628338877 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7628338876 rfl
  have hBridge11 : q11EdgeS004G007082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7628338877 : Int) * (8324463649598120212405714242636412072887458737560771372100605473389497528101320588050278437886551390654098923551117 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-63501829688402645842414007654055953191399559133468172407903681887896092957110703836864440638404809688785077277928836707875609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) = N3.frac (-63501829688402645842414007654055953191399559133468172407903681887896092957110703836864440638404809688785077277928836707875609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082P08AtanDown) = N3.frac (7628338877) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7628338877) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7628338877 : Int) * (38829315246889841993251052888092944937882321765244001937428843492497253477651549908418423637002178048546261845538836721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) = N3.frac (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat)) = N3.frac (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-63501829688402645842414007654055953191399559133468172407903681887896092957110703836864440638404809688785077277928836707875609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) - (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat))) = N3.frac (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-63501829688402645842414007654055953191399559133468172407903681887896092957110703836864440638404809688785077277928836707875609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (296203175065138635013504178367422542259068065172834087370351768234965256519292768825694050613199450541401442569345677172159502317 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15593703430313278470637103346259437135390978801219511710740142399905889139829546665430093511220421957790895621786193499038173021819241576446863796523 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) + (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat))) = N3.frac (-15593703430313278470637103346259437135390978801219511710740142399905889139829546665430093511220421957790895621786193499038173021819241576446863796523) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-61026711015 : Int) * 137438953472 - (-7628338877 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G007082P08AtanUp - q11EdgeS004G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15593703430313278470637103346259437135390978801219511710740142399905889139829546665430093511220421957790895621786193499038173021819241576446863796523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) + (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P08AtanUp - q11EdgeS004G007082P08AtanDown)) = N3.frac (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082P08AtanSeries.lo = N3.frac (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f5e01faebd74123
  have hBridge53 : q11EdgeS004G007082P08AtanSeries.hi = N3.frac (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e612608cb48bf8a9
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) - (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat))) = q11EdgeS004G007082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082P08AtanDown * q11EdgeS004G007082P08AtanH0) + (((-q11EdgeS004G007082P08AtanDown) * q11EdgeS004G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P08AtanUp - q11EdgeS004G007082P08AtanDown)) = q11EdgeS004G007082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2bf1b72e1ad35988 : q11EdgeS004G007082P08AtanShifted.lo = N3.frac (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6740a54badbe0407 : q11EdgeS004G007082P08AtanShifted.hi = N3.frac (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanShifted_exact : atanS q11EdgeS004G007082P08AtanReduced = q11EdgeS004G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P08AtanReduced q11EdgeS004G007082P08AtanRatio q11EdgeS004G007082P08AtanIndex q11EdgeS004G007082P08AtanSeries q11EdgeS004G007082P08AtanShifted
    q11EdgeS004G007082P08AtanIndex_exact q11EdgeS004G007082P08AtanRatio_exact q11EdgeS004G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P08AtanSeries.lo = N3.frac (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f5e01faebd74123
  have hBridge9 : q11EdgeS004G007082P08AtanSeries.hi = N3.frac (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e612608cb48bf8a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-15593703430313280523325106547670177778974934887457729566081834047646114616367300533739321189919309919850666371258385750950170027384784379512214853333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G007082P08AtanSeries.lo) = N3.frac (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-15593703430057493702387918874503231737529141580516700967832640509082610030281953722202999687343638552483071560765220469461967865686303559803418896683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G007082P08AtanSeries.hi) = N3.frac (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P08AtanShifted.lo = N3.frac (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2bf1b72e1ad35988
  have hBridge21 : q11EdgeS004G007082P08AtanShifted.hi = N3.frac (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6740a54badbe0407
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G007082P08AtanSeries.lo) = q11EdgeS004G007082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G007082P08AtanSeries.hi) = q11EdgeS004G007082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3b7c0ae2e2459f39 : q11EdgeS004G007082P08AtanPositive.lo = N3.frac (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2d299c19f54f2fd : q11EdgeS004G007082P08AtanPositive.hi = N3.frac (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P08AtanPositive_exact : atanP q11EdgeS004G007082P08AtanMagnitude = q11EdgeS004G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P08AtanMagnitude q11EdgeS004G007082P08AtanReduced q11EdgeS004G007082P08AtanShifted q11EdgeS004G007082P08AtanPositive
    q11EdgeS004G007082P08AtanReduced_exact q11EdgeS004G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08AtanMagnitude = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (206076481491574127591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68676703621574127590 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P08AtanShifted.lo = N3.frac (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2bf1b72e1ad35988
  have hBridge24 : q11EdgeS004G007082P08AtanShifted.hi = N3.frac (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6740a54badbe0407
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (15772196937938015338437062115750286777006021322631865938507173304016572084604768277187150978368565345265220790075908545769608585065455961496849317114915960588692677 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P08AtanShifted.hi) = N3.frac (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (15772196937913621606249941105917435960129518198263856852781953124913083940963654208008667850533678407925034367029972412082590098096155849500632842126078996780323643 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P08AtanShifted.lo) = N3.frac (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P08AtanPositive.lo = N3.frac (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b7c0ae2e2459f39
  have hBridge46 : q11EdgeS004G007082P08AtanPositive.hi = N3.frac (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2d299c19f54f2fd
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P08AtanShifted.hi) = q11EdgeS004G007082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P08AtanShifted.lo) = q11EdgeS004G007082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P08AtanValue_exact : atanI q11EdgeS004G007082P08AtanArgument = q11EdgeS004G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P08AtanArgument q11EdgeS004G007082P08AtanMagnitude q11EdgeS004G007082P08AtanPositive q11EdgeS004G007082P08AtanValue
    q11EdgeS004G007082P08AtanMagnitude_exact q11EdgeS004G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08AtanArgument = N3.frac (206076481491574127591) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (206076481491574127591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206076481491574127591 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P08AtanPositive.lo = N3.frac (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b7c0ae2e2459f39
  have hBridge10 : q11EdgeS004G007082P08AtanPositive.hi = N3.frac (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2d299c19f54f2fd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1080536034155 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9187902316017675804552380102241765046579000466832942246184071769193614561856495864953390636894794497468347333914699963391305845063566775427104410653690956211027968 rfl
  have hInt13 : (26358095081454961260706247730117844705213580160183051456733057979721198550347228726564826826308383220140028503610035110850010002544659567394013329067833751115043643 : Int) * 1099511627776 < ((1080536034155 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17633074599148009861071103024595617506988047288664728021006999788104067241872817481588812963510897763444434212175189816333855528928121154035679589346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P08AtanPositive.lo) = N3.frac (1080536034155) 1099511627776 := root129_rdn_cert (1080536034155 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1080536034157 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9188117732895096216017310852603754627230597629028277525081362828528626194546584337748183397033693407908116918636145998011898950101151335318649446758311186527158271 rfl
  have hInt17 : (26358095081479354993027473624526523950418200700185247455226113397602175045324298153529798363161916724212925944657999705841592397244409128288855610926629154570726597 : Int) * 1099511627776 ≤ (1080536034157 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17632859182270589449606172274233627926336450126469392742109708728769055609182729008794020203371998853004664627453743781713262423890536594144134553241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G007082P08AtanPositive.hi) = N3.frac (1080536034157) 1099511627776 := root129_rup_cert (1080536034157 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P08AtanValue.lo = N3.frac (1080536034155) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P08AtanValue.hi = N3.frac (1080536034157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080536034155 : Int) * 1099511627776 = (1080536034155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P08AtanPositive.lo) = q11EdgeS004G007082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1080536034157 : Int) * 1099511627776 = (1080536034157 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P08AtanPositive.hi) = q11EdgeS004G007082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P08 : EV := ⟨⟨((-112832115015 : Rat) / 549755813888), ((-112832115011 : Rat) / 549755813888)⟩, ⟨((35088049975 : Rat) / 274877906944), ((70176099953 : Rat) / 549755813888)⟩, ⟨((1080536034155 : Rat) / 1099511627776), ((1080536034157 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P08AtU_exact : edge q11EdgeS004G007082P08U q11EdgeS004G007082Y = q11EdgeS004G007082P08 := by
  refine q11Edge082_exact q11EdgeS004G007082P08U q11EdgeS004G007082Y q11EdgeS004G007082P08LogArgument q11EdgeS004G007082P08AtanArgument q11EdgeS004G007082P08LogValue q11EdgeS004G007082P08AtanValue q11EdgeS004G007082P08
    q11EdgeS004G007082P08LogArgument_exact q11EdgeS004G007082P08AtanArgument_exact q11EdgeS004G007082P08LogValue_exact q11EdgeS004G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P08U = N3.frac (206076481491574127591) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (206076481491574127591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206076481491574127591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P08LogValue.lo = N3.frac (35088049975) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G007082P08LogValue.hi = N3.frac (70176099953) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (35088049975 : Int) * (274877906944 : Int) = (35088049975 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) = N3.frac (35088049975) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (70176099953 : Int) * (549755813888 : Int) = (70176099953 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) = N3.frac (70176099953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P08AtanValue.lo = N3.frac (1080536034155) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P08AtanValue.hi = N3.frac (1080536034157) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((35088049975 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-239789856969 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-239789856969) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (206076481491574127591 : Int) * (-239789856969 : Int) * (59923367715910747490332180480000 : Int) = (-49415050021539335833706846531679 : Int) * 217999941800047045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (-49415050021539335833706846531679) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1080536034155 : Int) * (374521048224442171814576128 : Int) = (231977204802230833046640625 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.lo) = N3.frac (231977204802230833046640625) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59923367715910747490332180480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-49415050021539335833706846531679 : Int) * 374521048224442171814576128 + (231977204802230833046640625 : Int) * 59923367715910747490332180480000) * (59923367715910747490332180480000 : Int) = (-12298697253182402546244346531679 : Int) * 59923367715910747490332180480000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.lo)) = N3.frac (-12298697253182402546244346531679) (59923367715910747490332180480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((70176099953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-479579713935 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-479579713935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (206076481491574127591 : Int) * (-479579713935 : Int) * (23969347086364298996132872192000 : Int) = (-19766020008492088444587794136117 : Int) * 217999941800047045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (-19766020008492088444587794136117) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1080536034157 : Int) * (374521048224442171814576128 : Int) = (231977204802660207352484375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.hi) = N3.frac (231977204802660207352484375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23969347086364298996132872192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19766020008492088444587794136117 : Int) * 374521048224442171814576128 + (231977204802660207352484375 : Int) * 23969347086364298996132872192000) * (23969347086364298996132872192000 : Int) = (-4919478901121835174028794136117 : Int) * 23969347086364298996132872192000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.hi)) = N3.frac (-4919478901121835174028794136117) (23969347086364298996132872192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59923367715910747490332180480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225664230030 : Int) * 59923367715910747490332180480000 ≤ (-12298697253182402546244346531679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44755192747957806466398574084096 rfl
  have hInt80 : (-12298697253182402546244346531679 : Int) * 1099511627776 < ((-225664230030 : Int)+1) * 59923367715910747490332180480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15168174967952941023933606395903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.lo))) = N3.frac (-225664230030) 1099511627776 := root129_rdn_cert (-225664230030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23969347086364298996132872192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225664230022 : Int)-1) * 23969347086364298996132872192000 < (-4919478901121835174028794136117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16281270745704777310741838430207 rfl
  have hInt84 : (-4919478901121835174028794136117 : Int) * 1099511627776 ≤ (-225664230022 : Int) * 23969347086364298996132872192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7688076340659521685391033761792 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.hi))) = N3.frac (-225664230022) 1099511627776 := root129_rup_cert (-225664230022 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P08.g.lo = N3.frac (-112832115015) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225664230030 : Int) * 549755813888 = (-112832115015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.lo))) = q11EdgeS004G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P08.g.hi = N3.frac (-112832115011) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225664230022 : Int) * 549755813888 = (-112832115011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P08AtanValue.hi))) = q11EdgeS004G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P08.l.lo = N3.frac (35088049975) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (35088049975 : Int) * 274877906944 = (35088049975 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.lo) = q11EdgeS004G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P08.l.hi = N3.frac (70176099953) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (70176099953 : Int) * 549755813888 = (70176099953 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P08LogValue.hi) = q11EdgeS004G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P08.a.lo = N3.frac (1080536034155) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1080536034155 : Int) * 1099511627776 = (1080536034155 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P08AtanValue.lo = q11EdgeS004G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P08.a.hi = N3.frac (1080536034157) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1080536034157 : Int) * 1099511627776 = (1080536034157 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P08AtanValue.hi = q11EdgeS004G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P08_exact : edge (q11EdgeS004G007082X - pinnedEdge 8) q11EdgeS004G007082Y = q11EdgeS004G007082P08 := by
  rw [q11EdgeS004G007082P08U_exact]
  exact q11EdgeS004G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
