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
def q11EdgeS004G007082E0U : Rat := ((478576408741632933841 : Rat) / 217999941800047045000)
def q11EdgeS004G007082E0LogArgument : Rat := ((247914077962763857351174254813609083013281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082E0AtanArgument : Rat := ((478576408741632933841 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082E0U_exact : q11EdgeS004G007082X = q11EdgeS004G007082E0U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082E0U = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478576408741632933841 : Int) * 217999941800047045000 = (478576408741632933841 : Int) * 217999941800047045000 := rfl
  have hBridge6 : q11EdgeS004G007082X = q11EdgeS004G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G007082E0LogArgument_exact : q11EdgeS004G007082E0U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082E0LogArgument := by
  have hBridge1 : q11EdgeS004G007082E0U = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478576408741632933841 : Int) * (478576408741632933841 : Int) * (47523974624823898854523964213232025000000 : Int) = (229035379004038515614274254813609083013281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082E0U * q11EdgeS004G007082E0U) = N3.frac (229035379004038515614274254813609083013281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0U ^ 2) = (q11EdgeS004G007082E0U * q11EdgeS004G007082E0U) := pow_two q11EdgeS004G007082E0U
  have hBridge8 : (q11EdgeS004G007082E0U ^ 2) = N3.frac (229035379004038515614274254813609083013281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((229035379004038515614274254813609083013281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082E0U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082E0LogArgument = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 = (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082E0U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082E0AtanArgument_exact : q11EdgeS004G007082E0U / q11EdgeS004G007082Y = q11EdgeS004G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G007082E0U = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (478576408741632933841 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (478576408741632933841 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082E0U / q11EdgeS004G007082Y) = N3.frac (478576408741632933841) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082E0AtanArgument = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (478576408741632933841 : Int) * 137399777870000000000 = (478576408741632933841 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082E0U / q11EdgeS004G007082Y) = q11EdgeS004G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082E0LogK : Int := 2
def q11EdgeS004G007082E0LogDown : Rat := ((1433931050387 : Rat) / 1099511627776)
def q11EdgeS004G007082E0LogUp : Rat := ((358482762597 : Rat) / 274877906944)
def q11EdgeS004G007082E0LogY : Rat := ((334419422611 : Rat) / 2533442678163)
theorem q11EdgeS004G007082E0LogK_exact : logRed q11EdgeS004G007082E0LogArgument = q11EdgeS004G007082E0LogK := by
  have hBridge1 : q11EdgeS004G007082E0LogArgument = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23142513502938632196445683888702581553121 : Int) * 247914077962763857351174254813609083013281 + (-120725485233824826657224790141682154426866 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082E0LogArgument.num = (247914077962763857351174254813609083013281 : Int) ∧ q11EdgeS004G007082E0LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (23142513502938632196445683888702581553121) (-120725485233824826657224790141682154426866) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 247914077962763857351174254813609083013281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (247914077962763857351174254813609083013281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 247914077962763857351174254813609083013281 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (247914077962763857351174254813609083013281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082E0LogArgument / pow2z (2 : Int)) = N3.frac (247914077962763857351174254813609083013281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (247914077962763857351174254813609083013281 : Int) * 3 ≤ (4 : Int) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16641360108890809618860662970885150960157 rfl
  have hBridge42 : (q11EdgeS004G007082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (190095898499295595418095856852928100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190095898499295595418095856852928099999999 rfl
  have hInt45 : (2 : Int) * 190095898499295595418095856852928100000000 ≤ (247914077962763857351174254813609083013281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363550436889700381217331050734971049039843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 247914077962763857351174254813609083013281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G007082E0LogDown_exact : rdn (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK) = q11EdgeS004G007082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G007082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogArgument = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247914077962763857351174254813609083013281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK) = N3.frac (247914077962763857351174254813609083013281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1433931050387 : Int) * 190095898499295595418095856852928100000000 ≤ (247914077962763857351174254813609083013281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69188594617492130563143731683128636493056 rfl
  have hInt18 : (247914077962763857351174254813609083013281 : Int) * 1099511627776 < ((1433931050387 : Int)+1) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120907303881803464854952125169799463506943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK)) = N3.frac (1433931050387) 1099511627776 := root129_rdn_cert (1433931050387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082E0LogDown = N3.frac (1433931050387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1433931050387 : Int) * 1099511627776 = (1433931050387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK)) = q11EdgeS004G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082E0LogUp_exact : rup (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK) = q11EdgeS004G007082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G007082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogArgument = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190095898499295595418095856852928100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247914077962763857351174254813609083013281 : Int) * 1 * (190095898499295595418095856852928100000000 : Int) = (247914077962763857351174254813609083013281 : Int) * 47523974624823898854523964213232025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK) = N3.frac (247914077962763857351174254813609083013281) (190095898499295595418095856852928100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (190095898499295595418095856852928100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1433931050388 : Int)-1) * 190095898499295595418095856852928100000000 < (247914077962763857351174254813609083013281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69188594617492130563143731683128636493055 rfl
  have hInt18 : (247914077962763857351174254813609083013281 : Int) * 1099511627776 ≤ (1433931050388 : Int) * 190095898499295595418095856852928100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120907303881803464854952125169799463506944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK)) = N3.frac (1433931050388) 1099511627776 := root129_rup_cert (1433931050388 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082E0LogUp = N3.frac (358482762597) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1433931050388 : Int) * 274877906944 = (358482762597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082E0LogArgument / pow2z q11EdgeS004G007082E0LogK)) = q11EdgeS004G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082E0LogY_exact : logCoordinate q11EdgeS004G007082E0LogDown = q11EdgeS004G007082E0LogY := by
  have hBridge1 : q11EdgeS004G007082E0LogDown = N3.frac (1433931050387) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1433931050387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (334419422611 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082E0LogDown - (1 : Rat)) = N3.frac (334419422611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1433931050387 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2533442678163 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082E0LogDown + (1 : Rat)) = N3.frac (2533442678163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (334419422611 : Int) * 1099511627776 * (2533442678163 : Int) = (334419422611 : Int) * 1099511627776 * (2533442678163 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082E0LogDown - (1 : Rat)) / (q11EdgeS004G007082E0LogDown + (1 : Rat))) = N3.frac (334419422611) (2533442678163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082E0LogDown = ((q11EdgeS004G007082E0LogDown - (1 : Rat)) / (q11EdgeS004G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082E0LogDown = N3.frac (334419422611) (2533442678163) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt23 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334419422611 : Int) * 2533442678163 = (334419422611 : Int) * 2533442678163 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082E0LogDown = q11EdgeS004G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082E0LogH0 : Rat := ((4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148 : Rat) / 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865)
def q11EdgeS004G007082E0LogH1 : Rat := ((220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923 : Rat) / 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585)
def q11EdgeS004G007082E0LogH2 : Rat := ((20615909739642865566704780878457864534743145272160126736450884515345006575968 : Rat) / 101795182117710261327872965528727247143908607415128787473300934981142653273465)
def q11EdgeS004G007082E0LogH3 : Rat := ((459373567890420439040246847645562178069516841759655 : Rat) / 3172013701803383706940156133412704558018982410733597)
def q11EdgeS004G007082E0LogH4 : Rat := ((7956464110098902836679572 : Rat) / 70601649838914853967600259)
def q11EdgeS004G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082E0LogP1 : Rat := ((111836350219474618057321 : Rat) / 6418331803537713997054569)
def q11EdgeS004G007082E0LogP2 : Rat := ((12507369230412980450518850808106933160041697041 : Rat) / 41194983140303684505716313420944215039207563775761)
def q11EdgeS004G007082E0LogP3 : Rat := ((1398778525576746810954161658848824949625480750494422187811955454087161 : Rat) / 264403070435611068384085624749940901672489889389944902528054376574396502009)
def q11EdgeS004G007082E0LogP4 : Rat := ((156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681 : Rat) / 1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121)
def q11EdgeS004G007082E0LogP5 : Rat := ((17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601 : Rat) / 10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849)
def q11EdgeS004G007082E0LogP6 : Rat := ((1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921 : Rat) / 69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081)
theorem q11EdgeS004G007082E0LogH6_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 6 0 = q11EdgeS004G007082E0LogH6 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082E0LogH5_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 5 1 = q11EdgeS004G007082E0LogH5 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6418331803537713997054569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH6)) = q11EdgeS004G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 5 0 q11EdgeS004G007082E0LogH6 q11EdgeS004G007082E0LogH5 q11EdgeS004G007082E0LogH6_exact hBridge32
theorem q11EdgeS004G007082E0LogH4_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 4 2 = q11EdgeS004G007082E0LogH4 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH4 = N3.frac (7956464110098902836679572) (70601649838914853967600259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (1 : Int) * (70601649838914853967600259 : Int) = (111836350219474618057321 : Int) * 6418331803537713997054569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH5) = N3.frac (111836350219474618057321) (70601649838914853967600259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70601649838914853967600259 + (111836350219474618057321 : Int) * 9) * (70601649838914853967600259 : Int) = (7956464110098902836679572 : Int) * 9 * 70601649838914853967600259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH5)) = N3.frac (7956464110098902836679572) (70601649838914853967600259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7956464110098902836679572 : Int) * 70601649838914853967600259 = (7956464110098902836679572 : Int) * 70601649838914853967600259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH5)) = q11EdgeS004G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 4 1 q11EdgeS004G007082E0LogH5 q11EdgeS004G007082E0LogH4 q11EdgeS004G007082E0LogH5_exact hBridge32
theorem q11EdgeS004G007082E0LogH3_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 3 3 = q11EdgeS004G007082E0LogH3 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH3 = N3.frac (459373567890420439040246847645562178069516841759655) (3172013701803383706940156133412704558018982410733597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH4 = N3.frac (7956464110098902836679572) (70601649838914853967600259) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70601649838914853967600259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453144814543340529562879447630386365431283201533371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (7956464110098902836679572 : Int) * (453144814543340529562879447630386365431283201533371 : Int) = (889821906725701353909628573596544662604805746612 : Int) * 6418331803537713997054569 * 70601649838914853967600259 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH4) = N3.frac (889821906725701353909628573596544662604805746612) (453144814543340529562879447630386365431283201533371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453144814543340529562879447630386365431283201533371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3172013701803383706940156133412704558018982410733597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453144814543340529562879447630386365431283201533371 + (889821906725701353909628573596544662604805746612 : Int) * 7) * (3172013701803383706940156133412704558018982410733597 : Int) = (459373567890420439040246847645562178069516841759655 : Int) * 7 * 453144814543340529562879447630386365431283201533371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH4)) = N3.frac (459373567890420439040246847645562178069516841759655) (3172013701803383706940156133412704558018982410733597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3172013701803383706940156133412704558018982410733597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3172013701803383706940156133412704558018982410733597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (459373567890420439040246847645562178069516841759655 : Int) * 3172013701803383706940156133412704558018982410733597 = (459373567890420439040246847645562178069516841759655 : Int) * 3172013701803383706940156133412704558018982410733597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH4)) = q11EdgeS004G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 3 2 q11EdgeS004G007082E0LogH4 q11EdgeS004G007082E0LogH3 q11EdgeS004G007082E0LogH4_exact hBridge32
theorem q11EdgeS004G007082E0LogH2_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 2 4 = q11EdgeS004G007082E0LogH2 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH2 = N3.frac (20615909739642865566704780878457864534743145272160126736450884515345006575968) (101795182117710261327872965528727247143908607415128787473300934981142653273465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH3 = N3.frac (459373567890420439040246847645562178069516841759655) (3172013701803383706940156133412704558018982410733597) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3172013701803383706940156133412704558018982410733597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20359036423542052265574593105745449428781721483025757494660186996228530654693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (459373567890420439040246847645562178069516841759655 : Int) * (20359036423542052265574593105745449428781721483025757494660186996228530654693 : Int) = (51374663220162660226037554542483021192284757826873848358139503823295184255 : Int) * 6418331803537713997054569 * 3172013701803383706940156133412704558018982410733597 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH3) = N3.frac (51374663220162660226037554542483021192284757826873848358139503823295184255) (20359036423542052265574593105745449428781721483025757494660186996228530654693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20359036423542052265574593105745449428781721483025757494660186996228530654693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101795182117710261327872965528727247143908607415128787473300934981142653273465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20359036423542052265574593105745449428781721483025757494660186996228530654693 + (51374663220162660226037554542483021192284757826873848358139503823295184255 : Int) * 5) * (101795182117710261327872965528727247143908607415128787473300934981142653273465 : Int) = (20615909739642865566704780878457864534743145272160126736450884515345006575968 : Int) * 5 * 20359036423542052265574593105745449428781721483025757494660186996228530654693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH3)) = N3.frac (20615909739642865566704780878457864534743145272160126736450884515345006575968) (101795182117710261327872965528727247143908607415128787473300934981142653273465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101795182117710261327872965528727247143908607415128787473300934981142653273465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101795182117710261327872965528727247143908607415128787473300934981142653273465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20615909739642865566704780878457864534743145272160126736450884515345006575968 : Int) * 101795182117710261327872965528727247143908607415128787473300934981142653273465 = (20615909739642865566704780878457864534743145272160126736450884515345006575968 : Int) * 101795182117710261327872965528727247143908607415128787473300934981142653273465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH3)) = q11EdgeS004G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 2 3 q11EdgeS004G007082E0LogH3 q11EdgeS004G007082E0LogH2 q11EdgeS004G007082E0LogH3_exact hBridge32
theorem q11EdgeS004G007082E0LogH1_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 1 5 = q11EdgeS004G007082E0LogH1 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH1 = N3.frac (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923) (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH2 = N3.frac (20615909739642865566704780878457864534743145272160126736450884515345006575968) (101795182117710261327872965528727247143908607415128787473300934981142653273465) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101795182117710261327872965528727247143908607415128787473300934981142653273465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (20615909739642865566704780878457864534743145272160126736450884515345006575968 : Int) * (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) = (2305608101735777304533266159860475197582450547350727979463940558927339705609820444572155902165061728 : Int) * 6418331803537713997054569 * 101795182117710261327872965528727247143908607415128787473300934981142653273465 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH2) = N3.frac (2305608101735777304533266159860475197582450547350727979463940558927339705609820444572155902165061728) (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 + (2305608101735777304533266159860475197582450547350727979463940558927339705609820444572155902165061728 : Int) * 3) * (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) = (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923 : Int) * 3 * 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH2)) = N3.frac (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923) (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923 : Int) * 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 = (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923 : Int) * 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH2)) = q11EdgeS004G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 1 4 q11EdgeS004G007082E0LogH2 q11EdgeS004G007082E0LogH1 q11EdgeS004G007082E0LogH2_exact hBridge32
theorem q11EdgeS004G007082E0LogH0_exact : hsum (q11EdgeS004G007082E0LogY ^ 2) 0 6 = q11EdgeS004G007082E0LogH0 := by
  have hBridge1 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt2 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge6 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge8 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082E0LogH0 = N3.frac (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148) (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082E0LogH1 = N3.frac (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923) (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585) := rfl
  have hInt19 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111836350219474618057321 : Int) * (220090693046073561997046544625346885700744243526836650854798637811984485079296607093652480114193298923 : Int) * (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) = (24614139827547569799506466366306003337739094320682552076828867115822439232251556507464286764224790859037675521910910501565283 : Int) * 6418331803537713997054569 * 653355254833013354077539835396459231509485378938457768626004091759171436121060359947240972636084711585 := rfl
  have hBridge23 : ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH1) = N3.frac (24614139827547569799506466366306003337739094320682552076828867115822439232251556507464286764224790859037675521910910501565283) (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 + (24614139827547569799506466366306003337739094320682552076828867115822439232251556507464286764224790859037675521910910501565283 : Int) * 1) * (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) = (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148 : Int) * 1 * 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH1)) = N3.frac (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148) (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148 : Int) * 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 = (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148 : Int) * 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082E0LogY ^ 2) * q11EdgeS004G007082E0LogH1)) = q11EdgeS004G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 0 5 q11EdgeS004G007082E0LogH1 q11EdgeS004G007082E0LogH0 q11EdgeS004G007082E0LogH1_exact hBridge32
theorem q11EdgeS004G007082E0LogP0_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082E0LogP0 := by
  have hBridge1 : q11EdgeS004G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082E0LogP1_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082E0LogP1 := by
  have hBridge1 : q11EdgeS004G007082E0LogP1 = N3.frac (111836350219474618057321) (6418331803537713997054569) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (111836350219474618057321 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 1 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP0 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111836350219474618057321 : Int) * 6418331803537713997054569 = (111836350219474618057321 : Int) * 6418331803537713997054569 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP0 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 0 q11EdgeS004G007082E0LogP0 q11EdgeS004G007082E0LogP1 q11EdgeS004G007082E0LogP0_exact hBridge19
theorem q11EdgeS004G007082E0LogP2_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082E0LogP2 := by
  have hBridge1 : q11EdgeS004G007082E0LogP2 = N3.frac (12507369230412980450518850808106933160041697041) (41194983140303684505716313420944215039207563775761) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP1 = N3.frac (111836350219474618057321) (6418331803537713997054569) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41194983140303684505716313420944215039207563775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111836350219474618057321 : Int) * (111836350219474618057321 : Int) * (41194983140303684505716313420944215039207563775761 : Int) = (12507369230412980450518850808106933160041697041 : Int) * 6418331803537713997054569 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP1 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (12507369230412980450518850808106933160041697041) (41194983140303684505716313420944215039207563775761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41194983140303684505716313420944215039207563775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41194983140303684505716313420944215039207563775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12507369230412980450518850808106933160041697041 : Int) * 41194983140303684505716313420944215039207563775761 = (12507369230412980450518850808106933160041697041 : Int) * 41194983140303684505716313420944215039207563775761 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP1 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 1 q11EdgeS004G007082E0LogP1 q11EdgeS004G007082E0LogP2 q11EdgeS004G007082E0LogP1_exact hBridge19
theorem q11EdgeS004G007082E0LogP3_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082E0LogP3 := by
  have hBridge1 : q11EdgeS004G007082E0LogP3 = N3.frac (1398778525576746810954161658848824949625480750494422187811955454087161) (264403070435611068384085624749940901672489889389944902528054376574396502009) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP2 = N3.frac (12507369230412980450518850808106933160041697041) (41194983140303684505716313420944215039207563775761) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (41194983140303684505716313420944215039207563775761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (264403070435611068384085624749940901672489889389944902528054376574396502009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12507369230412980450518850808106933160041697041 : Int) * (111836350219474618057321 : Int) * (264403070435611068384085624749940901672489889389944902528054376574396502009 : Int) = (1398778525576746810954161658848824949625480750494422187811955454087161 : Int) * 41194983140303684505716313420944215039207563775761 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP2 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (1398778525576746810954161658848824949625480750494422187811955454087161) (264403070435611068384085624749940901672489889389944902528054376574396502009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (264403070435611068384085624749940901672489889389944902528054376574396502009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (264403070435611068384085624749940901672489889389944902528054376574396502009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1398778525576746810954161658848824949625480750494422187811955454087161 : Int) * 264403070435611068384085624749940901672489889389944902528054376574396502009 = (1398778525576746810954161658848824949625480750494422187811955454087161 : Int) * 264403070435611068384085624749940901672489889389944902528054376574396502009 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP2 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 2 q11EdgeS004G007082E0LogP2 q11EdgeS004G007082E0LogP3 q11EdgeS004G007082E0LogP2_exact hBridge19
theorem q11EdgeS004G007082E0LogP4_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082E0LogP4 := by
  have hBridge1 : q11EdgeS004G007082E0LogP4 = N3.frac (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681) (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP3 = N3.frac (1398778525576746810954161658848824949625480750494422187811955454087161) (264403070435611068384085624749940901672489889389944902528054376574396502009) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (264403070435611068384085624749940901672489889389944902528054376574396502009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1398778525576746810954161658848824949625480750494422187811955454087161 : Int) * (111836350219474618057321 : Int) * (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 : Int) = (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681 : Int) * 264403070435611068384085624749940901672489889389944902528054376574396502009 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP3 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681) (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681 : Int) * 1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 = (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681 : Int) * 1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP3 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 3 q11EdgeS004G007082E0LogP3 q11EdgeS004G007082E0LogP4 q11EdgeS004G007082E0LogP3_exact hBridge19
theorem q11EdgeS004G007082E0LogP5_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082E0LogP5 := by
  have hBridge1 : q11EdgeS004G007082E0LogP5 = N3.frac (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601) (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP4 = N3.frac (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681) (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156434285065881390858992577117065333691843310145351998562502387247544621448715297763228155681 : Int) * (111836350219474618057321 : Int) * (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 : Int) = (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601 : Int) * 1697026635929904815785817754276517484440221763476513684742867770803042691223533402460366162691129121 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP4 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601) (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601 : Int) * 10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 = (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601 : Int) * 10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP4 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 4 q11EdgeS004G007082E0LogP4 q11EdgeS004G007082E0LogP5 q11EdgeS004G007082E0LogP4_exact hBridge19
theorem q11EdgeS004G007082E0LogP6_exact : (q11EdgeS004G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082E0LogP6 := by
  have hBridge1 : q11EdgeS004G007082E0LogP6 = N3.frac (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921) (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081) := rfl
  have hBridge2 : q11EdgeS004G007082E0LogP5 = N3.frac (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601) (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849) := rfl
  have hBridge3 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hInt4 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge8 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge10 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge9.trans hBridge8
  have hInt11 : (10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17495039490961039252497487248213584564659549484561279186992318596935419399800157660830502961997367848018005969790601 : Int) * (111836350219474618057321 : Int) * (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 : Int) = (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921 : Int) * 10892080028839525533434908505456811162926439345725903860963627341228318975790430955688560791942896220956794200227898862003849 * 6418331803537713997054569 := rfl
  have hBridge15 : (q11EdgeS004G007082E0LogP5 * (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921) (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921 : Int) * 69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 = (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921 : Int) * 69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 := rfl
  have hBridge19 : (q11EdgeS004G007082E0LogP5 * (q11EdgeS004G007082E0LogY ^ 2)) = q11EdgeS004G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0LogY ^ 2) 5 q11EdgeS004G007082E0LogP5 q11EdgeS004G007082E0LogP6 q11EdgeS004G007082E0LogP5_exact hBridge19
def q11EdgeS004G007082E0LogPositive : QI := ⟨((1816225988371 : Rat) / 1099511627776), ((908112994195 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082E0LogPositive_exact : logPos q11EdgeS004G007082E0LogArgument q11EdgeS004G007082E0LogK = q11EdgeS004G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082E0LogArgument q11EdgeS004G007082E0LogK q11EdgeS004G007082E0LogDown q11EdgeS004G007082E0LogUp q11EdgeS004G007082E0LogY q11EdgeS004G007082E0LogH0 q11EdgeS004G007082E0LogP6 q11EdgeS004G007082E0LogPositive
    q11EdgeS004G007082E0LogDown_exact q11EdgeS004G007082E0LogUp_exact q11EdgeS004G007082E0LogY_exact q11EdgeS004G007082E0LogH0_exact q11EdgeS004G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0LogDown = N3.frac (1433931050387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082E0LogUp = N3.frac (358482762597) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G007082E0LogY = N3.frac (334419422611) (2533442678163) := rfl
  have hBridge7 : q11EdgeS004G007082E0LogH0 = N3.frac (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148) (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865) := rfl
  have hBridge8 : q11EdgeS004G007082E0LogP6 = N3.frac (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921) (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1433931050387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1433931050386 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2533442678163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2533442678162 rfl
  have hInt15 : (0 : Int) * 2533442678163 ≤ (334419422611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334419422611 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G007082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334419422611 : Int) * (4218064950930764900171946240967178301064418242425155538547825393488725244911567474447560191662239835927403442609651972373047148 : Int) * (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) = (1410602845425962444952087316524375641643850675348435939583032521500143375341745960559720575493354742261845632989973487656651750732840263428 : Int) * 2533442678163 * 4193450811103217330372439774600872297726679148104472986470996526372902805679315917940095904898015045068365767087741061871481865 := rfl
  have hBridge21 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0) = N3.frac (1410602845425962444952087316524375641643850675348435939583032521500143375341745960559720575493354742261845632989973487656651750732840263428) (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1410602845425962444952087316524375641643850675348435939583032521500143375341745960559720575493354742261845632989973487656651750732840263428 : Int) * (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) = (2821205690851924889904174633048751283287701350696871879166065043000286750683491921119441150986709484523691265979946975313303501465680526856 : Int) * 1 * 10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) = N3.frac (2821205690851924889904174633048751283287701350696871879166065043000286750683491921119441150986709484523691265979946975313303501465680526856) (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (177110402780549404008264547542725598104954972087628532064707028522942016411551220873793035990603199704400631127581076421944634972650177184778830398449291253799203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334419422611 : Int) * (1956581363614657732382469059498020608881819128291916619611222073079405268667124199947685474300467367338394607673476119904101814659785039921 : Int) * (177110402780549404008264547542725598104954972087628532064707028522942016411551220873793035990603199704400631127581076421944634972650177184778830398449291253799203 : Int) = (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 2533442678163 * 69908983655778707803221359552229235990608667965748747517661413090619453943603396532418280495951690912329576500831077991459165455821824288175141036081 := rfl
  have hBridge31 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) = N3.frac (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731) (177110402780549404008264547542725598104954972087628532064707028522942016411551220873793035990603199704400631127581076421944634972650177184778830398449291253799203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2533442678163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (334419422611 : Int) * (334419422611 : Int) * (6418331803537713997054569 : Int) = (111836350219474618057321 : Int) * 2533442678163 * 2533442678163 := rfl
  have hBridge36 : (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) = N3.frac (111836350219474618057321) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G007082E0LogY ^ 2) = (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogY) := pow_two q11EdgeS004G007082E0LogY
  have hBridge38 : (q11EdgeS004G007082E0LogY ^ 2) = N3.frac (111836350219474618057321) (6418331803537713997054569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6418331803537713997054569 - (111836350219474618057321 : Int) * 1) * (6418331803537713997054569 : Int) = (6306495453318239378997248 : Int) * 1 * 6418331803537713997054569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2)) = N3.frac (6306495453318239378997248) (6418331803537713997054569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (177110402780549404008264547542725598104954972087628532064707028522942016411551220873793035990603199704400631127581076421944634972650177184778830398449291253799203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6418331803537713997054569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (174024339043246180846143372461332373487711105534511068667819432022096185319780368048032746627426687864464722947251914514953269436376752047949265541126388738686976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6306495453318239378997248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 6418331803537713997054569 * (174024339043246180846143372461332373487711105534511068667819432022096185319780368048032746627426687864464722947251914514953269436376752047949265541126388738686976 : Int) = (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 177110402780549404008264547542725598104954972087628532064707028522942016411551220873793035990603199704400631127581076421944634972650177184778830398449291253799203 * (6306495453318239378997248 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))) = N3.frac (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731) (174024339043246180846143372461332373487711105534511068667819432022096185319780368048032746627426687864464722947251914514953269436376752047949265541126388738686976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (174024339043246180846143372461332373487711105534511068667819432022096185319780368048032746627426687864464722947251914514953269436376752047949265541126388738686976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * (87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 : Int) = (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 1 * 174024339043246180846143372461332373487711105534511068667819432022096185319780368048032746627426687864464722947251914514953269436376752047949265541126388738686976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2)))) = N3.frac (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731) (87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G007082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G007082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((358482762597 : Int) * 1099511627776 - (1433931050387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1433931050387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1433931050387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1433931050387 : Int) = (1 : Int) * 1099511627776 * (1433931050387 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) / q11EdgeS004G007082E0LogDown) = N3.frac (1) (1433931050387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2821205690851924889904174633048751283287701350696871879166065043000286750683491921119441150986709484523691265979946975313303501465680526856 : Int) * 87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 - (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995) * (1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360 : Int) = (269574558511051231483736359532900354096756537230764268019660116148201939496926512930330892735168522259625673327761264349437092807666333697032065089441822389738173 : Int) * 10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 * 87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) = N3.frac (269574558511051231483736359532900354096756537230764268019660116148201939496926512930330892735168522259625673327761264349437092807666333697032065089441822389738173) (1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G007082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((269574558511051231483736359532900354096756537230764268019660116148201939496926512930330892735168522259625673327761264349437092807666333697032065089441822389738173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360) * (96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000 : Int) = (159917846489440511637811285423685168502502818698016414219919273486970145619771155575105205327392133904271541932820904958662957442010393048973130186415781255512670800973428399149 : Int) * 1015141977752269388269169672691105512011648115617981233895613353462227747698718813613524355326655679209377550525636168003894071712197720279704048989903934309007360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogK : Rat) * L2.lo)) = N3.frac (159917846489440511637811285423685168502502818698016414219919273486970145619771155575105205327392133904271541932820904958662957442010393048973130186415781255512670800973428399149) (96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2821205690851924889904174633048751283287701350696871879166065043000286750683491921119441150986709484523691265979946975313303501465680526856 : Int) * 87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 + (654318809911456882759731860295900257519636611218718090588939804975313156702931004504330292721393976112753164549839754037626333549082648451756405053731 : Int) * 10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995) * (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) = (808723675578956011145011060391882292510982629718667366844290614785831604839051459760197848520808687269374598311176514566800061205632844439531980659948415522975689 : Int) * 10623867253626139530084588984809257978348633517550003367764768305897636944452702885679913307505896185160667714400434596793552500979086013995 * 87012169521623090423071686230666186743855552767255534333909716011048092659890184024016373313713343932232361473625957257476634718188376023974632770563194369343488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) = N3.frac (808723675578956011145011060391882292510982629718667366844290614785831604839051459760197848520808687269374598311176514566800061205632844439531980659948415522975689) (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1433931050387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((808723675578956011145011060391882292510982629718667366844290614785831604839051459760197848520808687269374598311176514566800061205632844439531980659948415522975689 : Int) * 1433931050387 + (1 : Int) * 3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080) * (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) = (808723675581079841249976627539748875448738910914421697935800919670625299814811642432493678746859017073236847757224455376754874172796899919636204423035753335107529 : Int) * 3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 * 1433931050387 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) / q11EdgeS004G007082E0LogDown)) = N3.frac (808723675581079841249976627539748875448738910914421697935800919670625299814811642432493678746859017073236847757224455376754874172796899919636204423035753335107529) (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G007082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((808723675581079841249976627539748875448738910914421697935800919670625299814811642432493678746859017073236847757224455376754874172796899919636204423035753335107529 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080) * (290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000 : Int) = (479753539472892128442644748071703377429818743308163958898627531375496253121311241208259567305451563758869558765257739404845136540828362740341648324538888918016897509382708865913 : Int) * 3045425933256808164807509018073316536034944346853943701686840060386683243096156440840573065979967037628132651576908504011682215136593160839112146969711802927022080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) / q11EdgeS004G007082E0LogDown)) + ((q11EdgeS004G007082E0LogK : Rat) * L2.hi)) = N3.frac (479753539472892128442644748071703377429818743308163958898627531375496253121311241208259567305451563758869558765257739404845136540828362740341648324538888918016897509382708865913) (290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1816225988371 : Int) * 96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000 ≤ (159917846489440511637811285423685168502502818698016414219919273486970145619771155575105205327392133904271541932820904958662957442010393048973130186415781255512670800973428399149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87566448976570797974395672831573156412053354553971063219373877305699629347295408706956100524843998021077567797245397235155284305669400830420612573218259915519984471702843162624 rfl
  have hInt114 : (159917846489440511637811285423685168502502818698016414219919273486970145619771155575105205327392133904271541932820904958662957442010393048973130186415781255512670800973428399149 : Int) * 1099511627776 < ((1816225988371 : Int)+1) * 96811483168818415476719825047598410798229991494939921750603995653364920396682626115181384594598358078897242596210114288701445742816707637758641146650689536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9245034192247617502324152216025254386176636940968858531230118347665291049387217408225284069754360057819674798964717053546161437147306807338028573432429620480015528297156837375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogK : Rat) * L2.lo))) = N3.frac (1816225988371) 1099511627776 := root129_rdn_cert (1816225988371 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1816225988390 : Int)-1) * 290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000 < (479753539472892128442644748071703377429818743308163958898627531375496253121311241208259567305451563758869558765257739404845136540828362740341648324538888918016897509382708865913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60299987018638206699269814614155391473092417531133705204310405706217898052085083928656150274254683238143980656988570461577621308933592077058180513267001902742458108309550399487 rfl
  have hInt118 : (479753539472892128442644748071703377429818743308163958898627531375496253121311241208259567305451563758869558765257739404845136540828362740341648324538888918016897509382708865913 : Int) * 1099511627776 ≤ (1816225988390 : Int) * 290434449506455246430159475142795232394689974484819765251811986960094761190047878345544153783795074236691727788630342866104337228450122913275923439952068608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230134462487817039730889660528639840921597556953686060047501581253876863137962794416888003509540390998547747131641772404526715919516530836217742926685066705257541891690449600512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) / q11EdgeS004G007082E0LogDown)) + ((q11EdgeS004G007082E0LogK : Rat) * L2.hi))) = N3.frac (1816225988390) 1099511627776 := root129_rup_cert (1816225988390 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G007082E0LogPositive.lo = N3.frac (1816225988371) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G007082E0LogPositive.hi = N3.frac (908112994195) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1816225988371 : Int) * 1099511627776 = (1816225988371 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogK : Rat) * L2.lo))) = q11EdgeS004G007082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1816225988390 : Int) * 549755813888 = (908112994195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G007082E0LogY * q11EdgeS004G007082E0LogP6) / ((1 : Rat) - (q11EdgeS004G007082E0LogY ^ 2))))) + ((q11EdgeS004G007082E0LogUp - q11EdgeS004G007082E0LogDown) / q11EdgeS004G007082E0LogDown)) + ((q11EdgeS004G007082E0LogK : Rat) * L2.hi))) = q11EdgeS004G007082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G007082E0LogValue : QI := ⟨((1816225988371 : Rat) / 1099511627776), ((908112994195 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082E0LogValue_exact : logI q11EdgeS004G007082E0LogArgument = q11EdgeS004G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082E0LogArgument q11EdgeS004G007082E0LogK q11EdgeS004G007082E0LogPositive q11EdgeS004G007082E0LogValue q11EdgeS004G007082E0LogK_exact q11EdgeS004G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0LogArgument = N3.frac (247914077962763857351174254813609083013281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (247914077962763857351174254813609083013281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247914077962763857351174254813609083013280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082E0LogPositive.lo = N3.frac (1816225988371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082E0LogPositive.hi = N3.frac (908112994195) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G007082E0LogValue.lo = N3.frac (1816225988371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082E0LogValue.hi = N3.frac (908112994195) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1816225988371 : Int) * 1099511627776 = (1816225988371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082E0LogPositive.lo = q11EdgeS004G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (908112994195 : Int) * 549755813888 = (908112994195 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G007082E0LogPositive.hi = q11EdgeS004G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082E0AtanMagnitude : Rat := ((478576408741632933841 : Rat) / 137399777870000000000)
def q11EdgeS004G007082E0AtanReduced : Rat := ((137399777870000000000 : Rat) / 478576408741632933841)
def q11EdgeS004G007082E0AtanRatio : Rat := ((71022702738367066159 : Rat) / 2051705412836531735364)
def q11EdgeS004G007082E0AtanDown : Rat := ((38061159759 : Rat) / 1099511627776)
def q11EdgeS004G007082E0AtanUp : Rat := ((2378822485 : Rat) / 68719476736)
def q11EdgeS004G007082E0AtanIndex : Nat := 1
theorem q11EdgeS004G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082E0AtanArgument = q11EdgeS004G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082E0AtanArgument = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (478576408741632933841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478576408741632933841 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082E0AtanMagnitude = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (478576408741632933841 : Int) * 137399777870000000000 = (478576408741632933841 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082E0AtanArgument = q11EdgeS004G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082E0AtanMagnitude = q11EdgeS004G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G007082E0AtanMagnitude = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (478576408741632933841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341176630871632933840 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (478576408741632933841 : Int) = (137399777870000000000 : Int) * 1 * (478576408741632933841 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082E0AtanMagnitude) = N3.frac (137399777870000000000) (478576408741632933841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082E0AtanReduced = N3.frac (137399777870000000000) (478576408741632933841) := rfl
  have hInt14 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 478576408741632933841 = (137399777870000000000 : Int) * 478576408741632933841 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082E0AtanMagnitude) = q11EdgeS004G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082E0AtanIndex_exact : atIdx q11EdgeS004G007082E0AtanReduced = q11EdgeS004G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G007082E0AtanReduced = N3.frac (137399777870000000000) (478576408741632933841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (478576408741632933841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478576408741632933840 rfl
  have hInt12 : (1 : Int) * 478576408741632933841 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 620621814218367066159 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (478576408741632933841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478576408741632933840 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137399777870000000000 : Int) * 8 < (3 : Int) * 478576408741632933841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336531003264898801522 rfl
  have hBridge25 : q11EdgeS004G007082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082E0AtanIndex]
theorem q11EdgeS004G007082E0AtanRatio_exact : (q11EdgeS004G007082E0AtanReduced - (q11EdgeS004G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082E0AtanReduced * ((q11EdgeS004G007082E0AtanIndex : Rat) / 4)) = q11EdgeS004G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G007082E0AtanReduced = N3.frac (137399777870000000000) (478576408741632933841) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1914305634966531735364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (1 : Int) * 478576408741632933841) * (1914305634966531735364 : Int) = (71022702738367066159 : Int) * 478576408741632933841 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082E0AtanReduced - ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (71022702738367066159) (1914305634966531735364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (478576408741632933841 : Int) = (34349944467500000000 : Int) * 478576408741632933841 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082E0AtanReduced * ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (478576408741632933841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 478576408741632933841 + (34349944467500000000 : Int) * 1) * (478576408741632933841 : Int) = (512926353209132933841 : Int) * 1 * 478576408741632933841 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082E0AtanReduced * ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (512926353209132933841) (478576408741632933841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914305634966531735364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (478576408741632933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2051705412836531735364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (512926353209132933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (71022702738367066159 : Int) * 478576408741632933841 * (2051705412836531735364 : Int) = (71022702738367066159 : Int) * 1914305634966531735364 * (512926353209132933841 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082E0AtanReduced - ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082E0AtanReduced * ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (71022702738367066159) (2051705412836531735364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082E0AtanRatio = N3.frac (71022702738367066159) (2051705412836531735364) := rfl
  have hInt35 : (2051705412836531735364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2051705412836531735364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (71022702738367066159 : Int) * 2051705412836531735364 = (71022702738367066159 : Int) * 2051705412836531735364 := rfl
  have hBridge38 : ((q11EdgeS004G007082E0AtanReduced - ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082E0AtanReduced * ((q11EdgeS004G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082E0AtanDown_exact : rdn q11EdgeS004G007082E0AtanRatio = q11EdgeS004G007082E0AtanDown := by
  have hBridge1 : q11EdgeS004G007082E0AtanRatio = N3.frac (71022702738367066159) (2051705412836531735364) := rfl
  have hInt2 : 0 < (2051705412836531735364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38061159759 : Int) * 2051705412836531735364 ≤ (71022702738367066159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536661829508860015108 rfl
  have hInt4 : (71022702738367066159 : Int) * 1099511627776 < ((38061159759 : Int)+1) * 2051705412836531735364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1515043583327671720255 rfl
  have hBridge5 : (rdn q11EdgeS004G007082E0AtanRatio) = N3.frac (38061159759) 1099511627776 := root129_rdn_cert (38061159759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38061159759 : Int) * 1099511627776 = (38061159759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082E0AtanRatio) = q11EdgeS004G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082E0AtanUp_exact : rup q11EdgeS004G007082E0AtanRatio = q11EdgeS004G007082E0AtanUp := by
  have hBridge1 : q11EdgeS004G007082E0AtanRatio = N3.frac (71022702738367066159) (2051705412836531735364) := rfl
  have hInt2 : 0 < (2051705412836531735364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38061159760 : Int)-1) * 2051705412836531735364 < (71022702738367066159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536661829508860015107 rfl
  have hInt4 : (71022702738367066159 : Int) * 1099511627776 ≤ (38061159760 : Int) * 2051705412836531735364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1515043583327671720256 rfl
  have hBridge5 : (rup q11EdgeS004G007082E0AtanRatio) = N3.frac (38061159760) 1099511627776 := root129_rup_cert (38061159760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082E0AtanUp = N3.frac (2378822485) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38061159760 : Int) * 68719476736 = (2378822485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082E0AtanRatio) = q11EdgeS004G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082E0AtanH0 : Rat := ((141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G007082E0AtanH1 : Rat := ((117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G007082E0AtanH2 : Rat := ((19418698002884259099918080586093611398158210749084313988196416507865451611 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G007082E0AtanH3 : Rat := ((16061549247993648342166735884256524693822737466695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G007082E0AtanH4 : Rat := ((13285146148821119833325207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082E0AtanP1 : Rat := ((1448651882200120938081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082E0AtanP2 : Rat := ((2098592275801953071197340626742419435962561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082E0AtanP3 : Rat := ((3040129650311134630748735017505416233236727926870196614515185441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082E0AtanP4 : Rat := ((4404089540055620665897656808053446570579014715876168178995686019501339213472593678721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082E0AtanP5 : Rat := ((6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082E0AtanP6 : Rat := ((9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082E0AtanH6_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 6 0 = q11EdgeS004G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082E0AtanH5_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 5 1 = q11EdgeS004G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1448651882200120938081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH6)) = q11EdgeS004G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 5 0 q11EdgeS004G007082E0AtanH6 q11EdgeS004G007082E0AtanH5 q11EdgeS004G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4483bde2e9882d4d : q11EdgeS004G007082E0AtanH4 = N3.frac (13285146148821119833325207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanH4_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 4 2 = q11EdgeS004G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH4 = N3.frac (13285146148821119833325207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4483bde2e9882d4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448651882200120938081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1448651882200120938081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH5) = N3.frac (-1448651882200120938081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1448651882200120938081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285146148821119833325207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH5)) = N3.frac (13285146148821119833325207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285146148821119833325207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285146148821119833325207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH5)) = q11EdgeS004G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 4 1 q11EdgeS004G007082E0AtanH5 q11EdgeS004G007082E0AtanH4 q11EdgeS004G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b755655d4a29e49a : q11EdgeS004G007082E0AtanH3 = N3.frac (16061549247993648342166735884256524693822737466695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanH3_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 3 3 = q11EdgeS004G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH3 = N3.frac (16061549247993648342166735884256524693822737466695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b755655d4a29e49a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH4 = N3.frac (13285146148821119833325207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4483bde2e9882d4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448651882200120938081 : Int) * (13285146148821119833325207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2138394663754822581971039374655503198931500863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH4) = N3.frac (-2138394663754822581971039374655503198931500863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2138394663754822581971039374655503198931500863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061549247993648342166735884256524693822737466695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH4)) = N3.frac (16061549247993648342166735884256524693822737466695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061549247993648342166735884256524693822737466695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061549247993648342166735884256524693822737466695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH4)) = q11EdgeS004G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 3 2 q11EdgeS004G007082E0AtanH4 q11EdgeS004G007082E0AtanH3 q11EdgeS004G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60c8c4e9b2c432e2 : q11EdgeS004G007082E0AtanH2 = N3.frac (19418698002884259099918080586093611398158210749084313988196416507865451611) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanH2_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 2 4 = q11EdgeS004G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH2 = N3.frac (19418698002884259099918080586093611398158210749084313988196416507865451611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60c8c4e9b2c432e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH3 = N3.frac (16061549247993648342166735884256524693822737466695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b755655d4a29e49a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448651882200120938081 : Int) * (16061549247993648342166735884256524693822737466695 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-3323941935593705099638384415698455188822423309498910228250341270673185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH3) = N3.frac (-3323941935593705099638384415698455188822423309498910228250341270673185) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-3323941935593705099638384415698455188822423309498910228250341270673185 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19418698002884259099918080586093611398158210749084313988196416507865451611 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH3)) = N3.frac (19418698002884259099918080586093611398158210749084313988196416507865451611) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19418698002884259099918080586093611398158210749084313988196416507865451611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19418698002884259099918080586093611398158210749084313988196416507865451611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH3)) = q11EdgeS004G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 2 3 q11EdgeS004G007082E0AtanH3 q11EdgeS004G007082E0AtanH2 q11EdgeS004G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_896aaa7d1c5efd4c : q11EdgeS004G007082E0AtanH1 = N3.frac (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanH1_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 1 5 = q11EdgeS004G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH1 = N3.frac (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_896aaa7d1c5efd4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH2 = N3.frac (19418698002884259099918080586093611398158210749084313988196416507865451611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60c8c4e9b2c432e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1448651882200120938081 : Int) * (19418698002884259099918080586093611398158210749084313988196416507865451611 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-28130933411754011433920792661616440177260551131694116366438915186855371511891710193324032698491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH2) = N3.frac (-28130933411754011433920792661616440177260551131694116366438915186855371511891710193324032698491) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-28130933411754011433920792661616440177260551131694116366438915186855371511891710193324032698491 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH2)) = N3.frac (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH2)) = q11EdgeS004G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 1 4 q11EdgeS004G007082E0AtanH2 q11EdgeS004G007082E0AtanH1 q11EdgeS004G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58a859afb1aa6389 : q11EdgeS004G007082E0AtanH0 = N3.frac (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanH0_exact : hsum (-q11EdgeS004G007082E0AtanDown ^ 2) 0 6 = q11EdgeS004G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge8 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (-1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082E0AtanH0 = N3.frac (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58a859afb1aa6389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082E0AtanH1 = N3.frac (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_896aaa7d1c5efd4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1448651882200120938081 : Int) * (117394894175414792497424431461340516982616967076220819997987971684661518803399555120682942683416207 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-56688111469299551210112371343706496056724194861478049119756304573549339057870694195146207208746052038344126915532959589 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH1) = N3.frac (-56688111469299551210112371343706496056724194861478049119756304573549339057870694195146207208746052038344126915532959589) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-56688111469299551210112371343706496056724194861478049119756304573549339057870694195146207208746052038344126915532959589 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH1)) = N3.frac (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082E0AtanDown ^ 2)) * q11EdgeS004G007082E0AtanH1)) = q11EdgeS004G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082E0AtanDown ^ 2) 0 5 q11EdgeS004G007082E0AtanH1 q11EdgeS004G007082E0AtanH0 q11EdgeS004G007082E0AtanH1_exact hBridge33
theorem q11EdgeS004G007082E0AtanP0_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e240a0392f56c28 : q11EdgeS004G007082E0AtanP1 = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP1_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP1 = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e240a0392f56c28
  have hBridge2 : q11EdgeS004G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP0 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448651882200120938081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1448651882200120938081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP0 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 0 q11EdgeS004G007082E0AtanP0 q11EdgeS004G007082E0AtanP1 q11EdgeS004G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dde9a96595fbdbc4 : q11EdgeS004G007082E0AtanP2 = N3.frac (2098592275801953071197340626742419435962561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP2_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP2 = N3.frac (2098592275801953071197340626742419435962561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde9a96595fbdbc4
  have hBridge2 : q11EdgeS004G007082E0AtanP1 = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e240a0392f56c28
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448651882200120938081 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2098592275801953071197340626742419435962561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP1 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (2098592275801953071197340626742419435962561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2098592275801953071197340626742419435962561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2098592275801953071197340626742419435962561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP1 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 1 q11EdgeS004G007082E0AtanP1 q11EdgeS004G007082E0AtanP2 q11EdgeS004G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7e473ce0ed7fa4b : q11EdgeS004G007082E0AtanP3 = N3.frac (3040129650311134630748735017505416233236727926870196614515185441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP3_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP3 = N3.frac (3040129650311134630748735017505416233236727926870196614515185441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7e473ce0ed7fa4b
  have hBridge2 : q11EdgeS004G007082E0AtanP2 = N3.frac (2098592275801953071197340626742419435962561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde9a96595fbdbc4
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2098592275801953071197340626742419435962561 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3040129650311134630748735017505416233236727926870196614515185441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP2 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (3040129650311134630748735017505416233236727926870196614515185441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3040129650311134630748735017505416233236727926870196614515185441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3040129650311134630748735017505416233236727926870196614515185441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP2 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 2 q11EdgeS004G007082E0AtanP2 q11EdgeS004G007082E0AtanP3 q11EdgeS004G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c45e973cff472e97 : q11EdgeS004G007082E0AtanP4 = N3.frac (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP4_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP4 = N3.frac (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c45e973cff472e97
  have hBridge2 : q11EdgeS004G007082E0AtanP3 = N3.frac (3040129650311134630748735017505416233236727926870196614515185441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7e473ce0ed7fa4b
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3040129650311134630748735017505416233236727926870196614515185441 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP3 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP3 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 3 q11EdgeS004G007082E0AtanP3 q11EdgeS004G007082E0AtanP4 q11EdgeS004G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f80614197eda87bb : q11EdgeS004G007082E0AtanP5 = N3.frac (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP5_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP5 = N3.frac (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f80614197eda87bb
  have hBridge2 : q11EdgeS004G007082E0AtanP4 = N3.frac (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c45e973cff472e97
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4404089540055620665897656808053446570579014715876168178995686019501339213472593678721 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP4 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP4 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 4 q11EdgeS004G007082E0AtanP4 q11EdgeS004G007082E0AtanP5 q11EdgeS004G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02896e25f32d7061 : q11EdgeS004G007082E0AtanP6 = N3.frac (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanP6_exact : (q11EdgeS004G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G007082E0AtanP6 = N3.frac (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02896e25f32d7061
  have hBridge2 : q11EdgeS004G007082E0AtanP5 = N3.frac (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f80614197eda87bb
  have hBridge3 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38061159759 : Int) * (38061159759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1448651882200120938081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082E0AtanDown ^ 2) = (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanDown) := pow_two q11EdgeS004G007082E0AtanDown
  have hBridge10 : (q11EdgeS004G007082E0AtanDown ^ 2) = N3.frac (1448651882200120938081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6379992601579439792479384386952867097423187381149191111724455881844041959792217451336406163491797248274401 : Int) * (1448651882200120938081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082E0AtanP5 * (q11EdgeS004G007082E0AtanDown ^ 2)) = N3.frac (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082E0AtanP5 * (q11EdgeS004G007082E0AtanDown ^ 2)) = q11EdgeS004G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082E0AtanDown ^ 2) 5 q11EdgeS004G007082E0AtanP5 q11EdgeS004G007082E0AtanP6 q11EdgeS004G007082E0AtanP5_exact hBridge19
def q11EdgeS004G007082E0AtanSeries : QI := ⟨((84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527 : Rat) / (715 * 2 ^ 520)), ((84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G007082E0AtanShifted : QI := ⟨((65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423 : Rat) / (68187713623046875 * 2 ^ 520)), ((65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G007082E0AtanPositive : QI := ⟨((302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Rat) / (68187713623046875 * 2 ^ 520)), ((302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G007082E0AtanValue : QI := ⟨((1419705969687 : Rat) / 1099511627776), ((1419705969689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1f310f039635a429 : q11EdgeS004G007082E0AtanSeries.lo = N3.frac (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_194d239e5c10b610 : q11EdgeS004G007082E0AtanSeries.hi = N3.frac (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanSeries_exact : atser q11EdgeS004G007082E0AtanRatio = q11EdgeS004G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082E0AtanRatio q11EdgeS004G007082E0AtanDown q11EdgeS004G007082E0AtanUp q11EdgeS004G007082E0AtanH0 q11EdgeS004G007082E0AtanP6 q11EdgeS004G007082E0AtanSeries
    q11EdgeS004G007082E0AtanDown_exact q11EdgeS004G007082E0AtanUp_exact q11EdgeS004G007082E0AtanH0_exact q11EdgeS004G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0AtanDown = N3.frac (38061159759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082E0AtanUp = N3.frac (2378822485) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G007082E0AtanH0 = N3.frac (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58a859afb1aa6389
  have hBridge7 : q11EdgeS004G007082E0AtanP6 = N3.frac (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02896e25f32d7061
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38061159759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38061159759 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (38061159759 : Int) * (141967055183310672879865442088821946592077094410745815156566508305162069871868395010435348223198834676936330331585579176091 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (5403430767846756551010347205765814777346411894011922437014761470511573865780303642315098260863967636661502821421676172801743144122069 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) = N3.frac (5403430767846756551010347205765814777346411894011922437014761470511573865780303642315098260863967636661502821421676172801743144122069) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38061159759 : Int) * (9242388290700901732258866811874121538348370610809274903333923099751986404203891912966072444063372343820340980946009586618364481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) = N3.frac (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat)) = N3.frac (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((5403430767846756551010347205765814777346411894011922437014761470511573865780303642315098260863967636661502821421676172801743144122069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) - ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat))) = N3.frac (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((5403430767846756551010347205765814777346411894011922437014761470511573865780303642315098260863967636661502821421676172801743144122069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (351776017287077954916864573671043938068860178815352224374741728823880847808000279308969806840263605898448274469640845829827119074632120079 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (84920510606750587922864012727191562890294467337155463373250554961249178236303213182360177535511531714968990986790878759367302939254114660706736434503945180217 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) + ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat))) = N3.frac (84920510606750587922864012727191562890294467337155463373250554961249178236303213182360177535511531714968990986790878759367302939254114660706736434503945180217) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2378822485 : Int) * 1099511627776 - (38061159759 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G007082E0AtanUp - q11EdgeS004G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((84920510606750587922864012727191562890294467337155463373250554961249178236303213182360177535511531714968990986790878759367302939254114660706736434503945180217 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) + ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G007082E0AtanUp - q11EdgeS004G007082E0AtanDown)) = N3.frac (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082E0AtanSeries.lo = N3.frac (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f310f039635a429
  have hBridge52 : q11EdgeS004G007082E0AtanSeries.hi = N3.frac (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194d239e5c10b610
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) - ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat))) = q11EdgeS004G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanH0) + ((q11EdgeS004G007082E0AtanDown * q11EdgeS004G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G007082E0AtanUp - q11EdgeS004G007082E0AtanDown)) = q11EdgeS004G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e22d3925a31465a8 : q11EdgeS004G007082E0AtanShifted.lo = N3.frac (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b18394a136979e0f : q11EdgeS004G007082E0AtanShifted.hi = N3.frac (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanShifted_exact : atanS q11EdgeS004G007082E0AtanReduced = q11EdgeS004G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082E0AtanReduced q11EdgeS004G007082E0AtanRatio q11EdgeS004G007082E0AtanIndex q11EdgeS004G007082E0AtanSeries q11EdgeS004G007082E0AtanShifted
    q11EdgeS004G007082E0AtanIndex_exact q11EdgeS004G007082E0AtanRatio_exact q11EdgeS004G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082E0AtanSeries.lo = N3.frac (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f310f039635a429
  have hBridge9 : q11EdgeS004G007082E0AtanSeries.hi = N3.frac (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194d239e5c10b610
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (84920510606750587884168650825612987849439364233340630185675935291560433555081623011733284276631500990982312234361882110537992747593621619425753336294411971527 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082E0AtanSeries.lo) = N3.frac (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (84920510608982638136339947172629404909596581245765711045256009334113475462435353975616309953897550578659387746170155015119108674624359963317427558497942656057 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082E0AtanSeries.hi) = N3.frac (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082E0AtanShifted.lo = N3.frac (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22d3925a31465a8
  have hBridge21 : q11EdgeS004G007082E0AtanShifted.hi = N3.frac (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b18394a136979e0f
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082E0AtanSeries.lo) = q11EdgeS004G007082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082E0AtanSeries.hi) = q11EdgeS004G007082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db37a4054b62d522 : q11EdgeS004G007082E0AtanPositive.lo = N3.frac (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f7cb290239b8c3f : q11EdgeS004G007082E0AtanPositive.hi = N3.frac (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082E0AtanPositive_exact : atanP q11EdgeS004G007082E0AtanMagnitude = q11EdgeS004G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082E0AtanMagnitude q11EdgeS004G007082E0AtanReduced q11EdgeS004G007082E0AtanShifted q11EdgeS004G007082E0AtanPositive
    q11EdgeS004G007082E0AtanReduced_exact q11EdgeS004G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0AtanMagnitude = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (478576408741632933841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341176630871632933840 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082E0AtanShifted.lo = N3.frac (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22d3925a31465a8
  have hBridge24 : q11EdgeS004G007082E0AtanShifted.hi = N3.frac (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b18394a136979e0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (65435277123920867469754638132022292623662234551904088290178701103759479059448593708070243198260954601047349802638755985018896055570478114293736335558082355032736367738078441 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082E0AtanShifted.hi) = N3.frac (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (65435277123708002569444157377741267404091190003510049421281480465278767573102275240243334223289624562505107213176360039337335273168854659495208003455943064713676001085766423 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082E0AtanShifted.lo) = N3.frac (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082E0AtanPositive.lo = N3.frac (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db37a4054b62d522
  have hBridge46 : q11EdgeS004G007082E0AtanPositive.hi = N3.frac (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f7cb290239b8c3f
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082E0AtanShifted.hi) = q11EdgeS004G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082E0AtanShifted.lo) = q11EdgeS004G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082E0AtanValue_exact : atanI q11EdgeS004G007082E0AtanArgument = q11EdgeS004G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082E0AtanArgument q11EdgeS004G007082E0AtanMagnitude q11EdgeS004G007082E0AtanPositive q11EdgeS004G007082E0AtanValue
    q11EdgeS004G007082E0AtanMagnitude_exact q11EdgeS004G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0AtanArgument = N3.frac (478576408741632933841) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (478576408741632933841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478576408741632933841 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082E0AtanPositive.lo = N3.frac (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db37a4054b62d522
  have hBridge10 : q11EdgeS004G007082E0AtanPositive.hi = N3.frac (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f7cb290239b8c3f
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1419705969687 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78735980321724018244349227870116447777533155743090712438744556677324112399081217490483752350780072410097789279226052103366735466875279303382920117621288890046939637538095104 rfl
  have hInt13 : (302205563804023528244102006754730063835535111700983634850897208843424920213324448396828263908086463676518949022723991545302202602520507527088863219658027869467024262930905879 : Int) * 1099511627776 < ((1419705969687 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155311448142850125461593835453056891605956750548988420009310776141549454043853013183670059250522074826190608635894492973792298376155526299930069605019095109953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS004G007082E0AtanPositive.lo) = N3.frac (1419705969687) 1099511627776 := root129_rdn_cert (1419705969687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1419705969689 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78735986180591881710410649751424125473574544483941878083186490856527657148387507373686205270029529076794447486338661074087816999632682350818787096632842368465351245134036991 rfl
  have hInt17 : (302205563804236393145582724651333959773635871565993540416711879013366027361911043528749540715272464868431960670192898227165205374497733707273186720975321187802649578196419817 : Int) * 1099511627776 ≤ (1419705969689 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 155311442283982261995532413571749213909915361808137254364868841962345909294546723300467606331272618159493950428781884003071216843398123252494202626007541631534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS004G007082E0AtanPositive.hi) = N3.frac (1419705969689) 1099511627776 := root129_rup_cert (1419705969689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082E0AtanValue.lo = N3.frac (1419705969687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082E0AtanValue.hi = N3.frac (1419705969689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419705969687 : Int) * 1099511627776 = (1419705969687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082E0AtanPositive.lo) = q11EdgeS004G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1419705969689 : Int) * 1099511627776 = (1419705969689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082E0AtanPositive.hi) = q11EdgeS004G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082E0 : EV := ⟨⟨((474625879803 : Rat) / 1099511627776), ((237312939913 : Rat) / 549755813888)⟩, ⟨((1816225988371 : Rat) / 2199023255552), ((908112994195 : Rat) / 1099511627776)⟩, ⟨((1419705969687 : Rat) / 1099511627776), ((1419705969689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082E0AtU_exact : edge q11EdgeS004G007082E0U q11EdgeS004G007082Y = q11EdgeS004G007082E0 := by
  refine q11Edge082_exact q11EdgeS004G007082E0U q11EdgeS004G007082Y q11EdgeS004G007082E0LogArgument q11EdgeS004G007082E0AtanArgument q11EdgeS004G007082E0LogValue q11EdgeS004G007082E0AtanValue q11EdgeS004G007082E0
    q11EdgeS004G007082E0LogArgument_exact q11EdgeS004G007082E0AtanArgument_exact q11EdgeS004G007082E0LogValue_exact q11EdgeS004G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082E0U = N3.frac (478576408741632933841) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (478576408741632933841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478576408741632933841 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082E0LogValue.lo = N3.frac (1816225988371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082E0LogValue.hi = N3.frac (908112994195) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1816225988371 : Int) * (2199023255552 : Int) = (1816225988371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) = N3.frac (1816225988371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (908112994195 : Int) * (1099511627776 : Int) = (908112994195 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) = N3.frac (908112994195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082E0AtanValue.lo = N3.frac (1419705969687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082E0AtanValue.hi = N3.frac (1419705969689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1816225988371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-382797267181 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-382797267181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (478576408741632933841 : Int) * (-382797267181 : Int) * (479386941727285979922657443840000 : Int) = (-183197741403594326173762173572221 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-183197741403594326173762173572221) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1419705969687 : Int) * (374521048224442171814576128 : Int) = (304792632618291802229203125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.lo) = N3.frac (304792632618291802229203125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-183197741403594326173762173572221 : Int) * 374521048224442171814576128 + (304792632618291802229203125 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (206936828347819180679617826427779 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.lo)) = N3.frac (206936828347819180679617826427779) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((908112994195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-191398633581 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-191398633581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (478576408741632933841 : Int) * (-191398633581 : Int) * (239693470863642989961328721920000 : Int) = (-91598870697250687203835573914621 : Int) * 217999941800047045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-91598870697250687203835573914621) (239693470863642989961328721920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1419705969689 : Int) * (374521048224442171814576128 : Int) = (304792632618721176535046875 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.hi) = N3.frac (304792632618721176535046875) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (239693470863642989961328721920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-91598870697250687203835573914621 : Int) * 374521048224442171814576128 + (304792632618721176535046875 : Int) * 239693470863642989961328721920000) * (239693470863642989961328721920000 : Int) = (103468414178730865778594426085379 : Int) * 239693470863642989961328721920000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.hi)) = N3.frac (103468414178730865778594426085379) (239693470863642989961328721920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (474625879803 : Int) * 479386941727285979922657443840000 ≤ (206936828347819180679617826427779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130767336582963104847256830869504 rfl
  have hInt80 : (206936828347819180679617826427779 : Int) * 1099511627776 < ((474625879803 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348619605144322875075400612970495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.lo))) = N3.frac (474625879803) 1099511627776 := root129_rdn_cert (474625879803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (239693470863642989961328721920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((474625879826 : Int)-1) * 239693470863642989961328721920000 < (103468414178730865778594426085379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93175714946843675132816579887103 rfl
  have hInt84 : (103468414178730865778594426085379 : Int) * 1099511627776 ≤ (474625879826 : Int) * 239693470863642989961328721920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146517755916799314828512142032896 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.hi))) = N3.frac (474625879826) 1099511627776 := root129_rup_cert (474625879826 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082E0.g.lo = N3.frac (474625879803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (474625879803 : Int) * 1099511627776 = (474625879803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.lo))) = q11EdgeS004G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082E0.g.hi = N3.frac (237312939913) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (474625879826 : Int) * 549755813888 = (237312939913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082E0AtanValue.hi))) = q11EdgeS004G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082E0.l.lo = N3.frac (1816225988371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1816225988371 : Int) * 2199023255552 = (1816225988371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.lo) = q11EdgeS004G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082E0.l.hi = N3.frac (908112994195) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (908112994195 : Int) * 1099511627776 = (908112994195 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082E0LogValue.hi) = q11EdgeS004G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082E0.a.lo = N3.frac (1419705969687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1419705969687 : Int) * 1099511627776 = (1419705969687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082E0AtanValue.lo = q11EdgeS004G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082E0.a.hi = N3.frac (1419705969689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1419705969689 : Int) * 1099511627776 = (1419705969689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082E0AtanValue.hi = q11EdgeS004G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082E0_exact : edge (q11EdgeS004G007082X) q11EdgeS004G007082Y = q11EdgeS004G007082E0 := by
  rw [q11EdgeS004G007082E0U_exact]
  exact q11EdgeS004G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
