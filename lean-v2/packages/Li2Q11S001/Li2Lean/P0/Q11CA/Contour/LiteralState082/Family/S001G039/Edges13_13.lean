/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082F04U : Rat := ((34613064520545858038189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082F04LogArgument : Rat := ((1198552890674046742020493422906415543782399721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082F04AtanArgument : Rat := ((388910837309504022901 : Rat) / 7854367950000000000)
theorem q11EdgeS001G039082F04U_exact : q11EdgeS001G039082X + frequencyEdge 4 = q11EdgeS001G039082F04U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 2 + (9 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (34613064520545858038189 : Int) * 5018636378809567805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G039082X + frequencyEdge 4) = N3.frac (34613064520545858038189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082F04U = N3.frac (34613064520545858038189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34613064520545858038189 : Int) * 5018636378809567805000 = (34613064520545858038189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X + frequencyEdge 4) = q11EdgeS001G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082F04LogArgument_exact : q11EdgeS001G039082F04U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082F04LogArgument := by
  have hBridge1 : q11EdgeS001G039082F04U = N3.frac (34613064520545858038189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34613064520545858038189 : Int) * (34613064520545858038189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (1198064235503470469389490922906415543782399721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082F04U * q11EdgeS001G039082F04U) = N3.frac (1198064235503470469389490922906415543782399721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04U ^ 2) = (q11EdgeS001G039082F04U * q11EdgeS001G039082F04U) := pow_two q11EdgeS001G039082F04U
  have hBridge8 : (q11EdgeS001G039082F04U ^ 2) = N3.frac (1198064235503470469389490922906415543782399721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1198064235503470469389490922906415543782399721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082F04U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082F04LogArgument = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 = (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082F04U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082F04AtanArgument_exact : q11EdgeS001G039082F04U / q11EdgeS001G039082Y = q11EdgeS001G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G039082F04U = N3.frac (34613064520545858038189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34613064520545858038189 : Int) * 1003727275761913561 * (7854367950000000000 : Int) = (388910837309504022901 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082F04U / q11EdgeS001G039082Y) = N3.frac (388910837309504022901) (7854367950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082F04AtanArgument = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hInt10 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388910837309504022901 : Int) * 7854367950000000000 = (388910837309504022901 : Int) * 7854367950000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082F04U / q11EdgeS001G039082Y) = q11EdgeS001G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082F04LogK : Int := 6
def q11EdgeS001G039082F04LogDown : Rat := ((204383392773 : Rat) / 274877906944)
def q11EdgeS001G039082F04LogUp : Rat := ((817533571093 : Rat) / 1099511627776)
def q11EdgeS001G039082F04LogY : Rat := ((-70494514171 : Rat) / 479261299717)
theorem q11EdgeS001G039082F04LogK_exact : logRed q11EdgeS001G039082F04LogArgument = q11EdgeS001G039082F04LogK := by
  have hBridge1 : q11EdgeS001G039082F04LogArgument = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1454200885161583554384404035019016302009319 : Int) * 1198552890674046742020493422906415543782399721 + (69200645825630783949828172678751340821953357 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082F04LogArgument.num = (1198552890674046742020493422906415543782399721 : Int) ∧ q11EdgeS001G039082F04LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (-1454200885161583554384404035019016302009319) (69200645825630783949828172678751340821953357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1198552890674046742020493422906415543782399721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1198552890674046742020493422906415543782399721 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1198552890674046742020493422906415543782399721 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805974755286745976253331859548560576800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1198552890674046742020493422906415543782399721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082F04LogArgument / pow2z (5 : Int)) = N3.frac (1198552890674046742020493422906415543782399721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (805974755286745976253331859548560576800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805974755286745976253331859548560576799999999 rfl
  have hInt41 : (4 : Int) * 805974755286745976253331859548560576800000000 < (1198552890674046742020493422906415543782399721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371759650875156321048152830525004324147199162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1198552890674046742020493422906415543782399721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G039082F04LogDown_exact : rdn (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK) = q11EdgeS001G039082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogArgument = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611949510573491952506663719097121153600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198552890674046742020493422906415543782399721 : Int) * 1 * (1611949510573491952506663719097121153600000000 : Int) = (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK) = N3.frac (1198552890674046742020493422906415543782399721) (1611949510573491952506663719097121153600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1611949510573491952506663719097121153600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817533571092 : Int) * 1611949510573491952506663719097121153600000000 ≤ (1198552890674046742020493422906415543782399721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1502814310765811370311504778471861444998250496 rfl
  have hInt18 : (1198552890674046742020493422906415543782399721 : Int) * 1099511627776 < ((817533571092 : Int)+1) * 1611949510573491952506663719097121153600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109135199807680582195158940625259708601749503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK)) = N3.frac (817533571092) 1099511627776 := root129_rdn_cert (817533571092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F04LogDown = N3.frac (204383392773) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817533571092 : Int) * 274877906944 = (204383392773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK)) = q11EdgeS001G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F04LogUp_exact : rup (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK) = q11EdgeS001G039082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogArgument = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1611949510573491952506663719097121153600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198552890674046742020493422906415543782399721 : Int) * 1 * (1611949510573491952506663719097121153600000000 : Int) = (1198552890674046742020493422906415543782399721 : Int) * 25186711102710811757916620610892518025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK) = N3.frac (1198552890674046742020493422906415543782399721) (1611949510573491952506663719097121153600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1611949510573491952506663719097121153600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817533571093 : Int)-1) * 1611949510573491952506663719097121153600000000 < (1198552890674046742020493422906415543782399721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1502814310765811370311504778471861444998250495 rfl
  have hInt18 : (1198552890674046742020493422906415543782399721 : Int) * 1099511627776 ≤ (817533571093 : Int) * 1611949510573491952506663719097121153600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109135199807680582195158940625259708601749504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK)) = N3.frac (817533571093) 1099511627776 := root129_rup_cert (817533571093 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F04LogUp = N3.frac (817533571093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817533571093 : Int) * 1099511627776 = (817533571093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082F04LogArgument / pow2z q11EdgeS001G039082F04LogK)) = q11EdgeS001G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F04LogY_exact : logCoordinate q11EdgeS001G039082F04LogDown = q11EdgeS001G039082F04LogY := by
  have hBridge1 : q11EdgeS001G039082F04LogDown = N3.frac (204383392773) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204383392773 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70494514171 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082F04LogDown - (1 : Rat)) = N3.frac (-70494514171) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204383392773 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479261299717 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082F04LogDown + (1 : Rat)) = N3.frac (479261299717) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70494514171 : Int) * 274877906944 * (479261299717 : Int) = (-70494514171 : Int) * 274877906944 * (479261299717 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082F04LogDown - (1 : Rat)) / (q11EdgeS001G039082F04LogDown + (1 : Rat))) = N3.frac (-70494514171) (479261299717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082F04LogDown = ((q11EdgeS001G039082F04LogDown - (1 : Rat)) / (q11EdgeS001G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082F04LogDown = N3.frac (-70494514171) (479261299717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt23 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70494514171 : Int) * 479261299717 = (-70494514171 : Int) * 479261299717 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082F04LogDown = q11EdgeS001G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082F04LogH0 : Rat := ((2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492 : Rat) / 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785)
def q11EdgeS001G039082F04LogH1 : Rat := ((3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227 : Rat) / 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065)
def q11EdgeS001G039082F04LogH2 : Rat := ((8529838030418318458271080874579850610956279973685482113355989540165853792 : Rat) / 41989181220927439645198327910975515143615307104456334703671479903985317585)
def q11EdgeS001G039082F04LogH3 : Rat := ((5312502654298751478519934649415719089044948137855 : Rat) / 36561388390055661144522241875986002675026560609253)
def q11EdgeS001G039082F04LogH4 : Rat := ((2571330616224557025436148 : Rat) / 22739447947236382323728811)
def q11EdgeS001G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F04LogP1 : Rat := ((4969476528205319817241 : Rat) / 229691393406428104280089)
def q11EdgeS001G039082F04LogP2 : Rat := ((24695696964383598809066954665847877640852081 : Rat) / 52758136204986524018069613096660898520961847921)
def q11EdgeS001G039082F04LogP3 : Rat := ((122724686412175662257193343786066603540554748910982247506434528521 : Rat) / 12118089818449477531081768516876050546497924128270226465706054806344969)
def q11EdgeS001G039082F04LogP4 : Rat := ((609877448556665297185084764074527718623225398853260144986070437289672620455463722030561 : Rat) / 2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241)
def q11EdgeS001G039082F04LogP5 : Rat := ((3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201 : Rat) / 639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449)
def q11EdgeS001G039082F04LogP6 : Rat := ((15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441 : Rat) / 146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961)
theorem q11EdgeS001G039082F04LogH6_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 6 0 = q11EdgeS001G039082F04LogH6 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082F04LogH5_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 5 1 = q11EdgeS001G039082F04LogH5 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229691393406428104280089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH6)) = q11EdgeS001G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 5 0 q11EdgeS001G039082F04LogH6 q11EdgeS001G039082F04LogH5 q11EdgeS001G039082F04LogH6_exact hBridge32
theorem q11EdgeS001G039082F04LogH4_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 4 2 = q11EdgeS001G039082F04LogH4 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH4 = N3.frac (2571330616224557025436148) (22739447947236382323728811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2526605327470709147080979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (1 : Int) * (2526605327470709147080979 : Int) = (4969476528205319817241 : Int) * 229691393406428104280089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH5) = N3.frac (4969476528205319817241) (2526605327470709147080979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2526605327470709147080979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22739447947236382323728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2526605327470709147080979 + (4969476528205319817241 : Int) * 9) * (22739447947236382323728811 : Int) = (2571330616224557025436148 : Int) * 9 * 2526605327470709147080979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH5)) = N3.frac (2571330616224557025436148) (22739447947236382323728811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22739447947236382323728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22739447947236382323728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2571330616224557025436148 : Int) * 22739447947236382323728811 = (2571330616224557025436148 : Int) * 22739447947236382323728811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH5)) = q11EdgeS001G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 4 1 q11EdgeS001G039082F04LogH5 q11EdgeS001G039082F04LogH4 q11EdgeS001G039082F04LogH5_exact hBridge32
theorem q11EdgeS001G039082F04LogH3_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 3 3 = q11EdgeS001G039082F04LogH3 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH3 = N3.frac (5312502654298751478519934649415719089044948137855) (36561388390055661144522241875986002675026560609253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH4 = N3.frac (2571330616224557025436148) (22739447947236382323728811) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22739447947236382323728811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5223055484293665877788891696569428953575222944179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (2571330616224557025436148 : Int) * (5223055484293665877788891696569428953575222944179 : Int) = (12778167143583657247291850406612876495675027668 : Int) * 229691393406428104280089 * 22739447947236382323728811 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH4) = N3.frac (12778167143583657247291850406612876495675027668) (5223055484293665877788891696569428953575222944179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5223055484293665877788891696569428953575222944179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36561388390055661144522241875986002675026560609253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5223055484293665877788891696569428953575222944179 + (12778167143583657247291850406612876495675027668 : Int) * 7) * (36561388390055661144522241875986002675026560609253 : Int) = (5312502654298751478519934649415719089044948137855 : Int) * 7 * 5223055484293665877788891696569428953575222944179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH4)) = N3.frac (5312502654298751478519934649415719089044948137855) (36561388390055661144522241875986002675026560609253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36561388390055661144522241875986002675026560609253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36561388390055661144522241875986002675026560609253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5312502654298751478519934649415719089044948137855 : Int) * 36561388390055661144522241875986002675026560609253 = (5312502654298751478519934649415719089044948137855 : Int) * 36561388390055661144522241875986002675026560609253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH4)) = q11EdgeS001G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 3 2 q11EdgeS001G039082F04LogH4 q11EdgeS001G039082F04LogH3 q11EdgeS001G039082F04LogH4_exact hBridge32
theorem q11EdgeS001G039082F04LogH2_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 2 4 = q11EdgeS001G039082F04LogH2 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH2 = N3.frac (8529838030418318458271080874579850610956279973685482113355989540165853792) (41989181220927439645198327910975515143615307104456334703671479903985317585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH3 = N3.frac (5312502654298751478519934649415719089044948137855) (36561388390055661144522241875986002675026560609253) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36561388390055661144522241875986002675026560609253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8397836244185487929039665582195103028723061420891266940734295980797063517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (5312502654298751478519934649415719089044948137855 : Int) * (8397836244185487929039665582195103028723061420891266940734295980797063517 : Int) = (26400357246566105846283058476949516446643710558843034524338711873758055 : Int) * 229691393406428104280089 * 36561388390055661144522241875986002675026560609253 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH3) = N3.frac (26400357246566105846283058476949516446643710558843034524338711873758055) (8397836244185487929039665582195103028723061420891266940734295980797063517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8397836244185487929039665582195103028723061420891266940734295980797063517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41989181220927439645198327910975515143615307104456334703671479903985317585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8397836244185487929039665582195103028723061420891266940734295980797063517 + (26400357246566105846283058476949516446643710558843034524338711873758055 : Int) * 5) * (41989181220927439645198327910975515143615307104456334703671479903985317585 : Int) = (8529838030418318458271080874579850610956279973685482113355989540165853792 : Int) * 5 * 8397836244185487929039665582195103028723061420891266940734295980797063517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH3)) = N3.frac (8529838030418318458271080874579850610956279973685482113355989540165853792) (41989181220927439645198327910975515143615307104456334703671479903985317585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41989181220927439645198327910975515143615307104456334703671479903985317585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41989181220927439645198327910975515143615307104456334703671479903985317585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8529838030418318458271080874579850610956279973685482113355989540165853792 : Int) * 41989181220927439645198327910975515143615307104456334703671479903985317585 = (8529838030418318458271080874579850610956279973685482113355989540165853792 : Int) * 41989181220927439645198327910975515143615307104456334703671479903985317585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH3)) = q11EdgeS001G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 2 3 q11EdgeS001G039082F04LogH3 q11EdgeS001G039082F04LogH2 q11EdgeS001G039082F04LogH3_exact hBridge32
theorem q11EdgeS001G039082F04LogH1_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 1 5 = q11EdgeS001G039082F04LogH1 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH1 = N3.frac (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227) (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH2 = N3.frac (8529838030418318458271080874579850610956279973685482113355989540165853792) (41989181220927439645198327910975515143615307104456334703671479903985317585) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41989181220927439645198327910975515143615307104456334703671479903985317585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (8529838030418318458271080874579850610956279973685482113355989540165853792 : Int) * (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) = (42388829881556928385108104412045034682897958333529086613124756804796949863983354905402166827872 : Int) * 229691393406428104280089 * 41989181220927439645198327910975515143615307104456334703671479903985317585 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH2) = N3.frac (42388829881556928385108104412045034682897958333529086613124756804796949863983354905402166827872) (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 + (42388829881556928385108104412045034682897958333529086613124756804796949863983354905402166827872 : Int) * 3) * (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) = (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227 : Int) * 3 * 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH2)) = N3.frac (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227) (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227 : Int) * 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 = (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227 : Int) * 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH2)) = q11EdgeS001G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 1 4 q11EdgeS001G039082F04LogH2 q11EdgeS001G039082F04LogH1 q11EdgeS001G039082F04LogH2_exact hBridge32
theorem q11EdgeS001G039082F04LogH0_exact : hsum (q11EdgeS001G039082F04LogY ^ 2) 0 6 = q11EdgeS001G039082F04LogH0 := by
  have hBridge1 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt2 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge6 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge8 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F04LogH0 = N3.frac (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492) (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F04LogH1 = N3.frac (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227) (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065) := rfl
  have hInt19 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4969476528205319817241 : Int) * (3257240010758172824359668735979871975296767565482012439500634839971652148101830591484319652516227 : Int) * (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) = (16186777780193983258541781331452022839404971045957073807585248172489320450019283778882776115329609657591712353426869707 : Int) * 229691393406428104280089 * 9644553542629847687923681894703480821841608821445450058662530249500565594713541709736752457065065 := rfl
  have hBridge23 : ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH1) = N3.frac (16186777780193983258541781331452022839404971045957073807585248172489320450019283778882776115329609657591712353426869707) (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 + (16186777780193983258541781331452022839404971045957073807585248172489320450019283778882776115329609657591712353426869707 : Int) * 1) * (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) = (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492 : Int) * 1 * 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH1)) = N3.frac (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492) (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492 : Int) * 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 = (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492 : Int) * 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F04LogY ^ 2) * q11EdgeS001G039082F04LogH1)) = q11EdgeS001G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 0 5 q11EdgeS001G039082F04LogH1 q11EdgeS001G039082F04LogH0 q11EdgeS001G039082F04LogH1_exact hBridge32
theorem q11EdgeS001G039082F04LogP0_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F04LogP0 := by
  have hBridge1 : q11EdgeS001G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082F04LogP1_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F04LogP1 := by
  have hBridge1 : q11EdgeS001G039082F04LogP1 = N3.frac (4969476528205319817241) (229691393406428104280089) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4969476528205319817241 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 1 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP0 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4969476528205319817241 : Int) * 229691393406428104280089 = (4969476528205319817241 : Int) * 229691393406428104280089 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP0 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 0 q11EdgeS001G039082F04LogP0 q11EdgeS001G039082F04LogP1 q11EdgeS001G039082F04LogP0_exact hBridge19
theorem q11EdgeS001G039082F04LogP2_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F04LogP2 := by
  have hBridge1 : q11EdgeS001G039082F04LogP2 = N3.frac (24695696964383598809066954665847877640852081) (52758136204986524018069613096660898520961847921) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP1 = N3.frac (4969476528205319817241) (229691393406428104280089) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52758136204986524018069613096660898520961847921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4969476528205319817241 : Int) * (4969476528205319817241 : Int) * (52758136204986524018069613096660898520961847921 : Int) = (24695696964383598809066954665847877640852081 : Int) * 229691393406428104280089 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP1 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (24695696964383598809066954665847877640852081) (52758136204986524018069613096660898520961847921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52758136204986524018069613096660898520961847921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52758136204986524018069613096660898520961847921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24695696964383598809066954665847877640852081 : Int) * 52758136204986524018069613096660898520961847921 = (24695696964383598809066954665847877640852081 : Int) * 52758136204986524018069613096660898520961847921 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP1 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 1 q11EdgeS001G039082F04LogP1 q11EdgeS001G039082F04LogP2 q11EdgeS001G039082F04LogP1_exact hBridge19
theorem q11EdgeS001G039082F04LogP3_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F04LogP3 := by
  have hBridge1 : q11EdgeS001G039082F04LogP3 = N3.frac (122724686412175662257193343786066603540554748910982247506434528521) (12118089818449477531081768516876050546497924128270226465706054806344969) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP2 = N3.frac (24695696964383598809066954665847877640852081) (52758136204986524018069613096660898520961847921) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (52758136204986524018069613096660898520961847921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12118089818449477531081768516876050546497924128270226465706054806344969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24695696964383598809066954665847877640852081 : Int) * (4969476528205319817241 : Int) * (12118089818449477531081768516876050546497924128270226465706054806344969 : Int) = (122724686412175662257193343786066603540554748910982247506434528521 : Int) * 52758136204986524018069613096660898520961847921 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP2 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (122724686412175662257193343786066603540554748910982247506434528521) (12118089818449477531081768516876050546497924128270226465706054806344969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12118089818449477531081768516876050546497924128270226465706054806344969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12118089818449477531081768516876050546497924128270226465706054806344969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122724686412175662257193343786066603540554748910982247506434528521 : Int) * 12118089818449477531081768516876050546497924128270226465706054806344969 = (122724686412175662257193343786066603540554748910982247506434528521 : Int) * 12118089818449477531081768516876050546497924128270226465706054806344969 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP2 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 2 q11EdgeS001G039082F04LogP2 q11EdgeS001G039082F04LogP3 q11EdgeS001G039082F04LogP2_exact hBridge19
theorem q11EdgeS001G039082F04LogP4_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F04LogP4 := by
  have hBridge1 : q11EdgeS001G039082F04LogP4 = N3.frac (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561) (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP3 = N3.frac (122724686412175662257193343786066603540554748910982247506434528521) (12118089818449477531081768516876050546497924128270226465706054806344969) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (12118089818449477531081768516876050546497924128270226465706054806344969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122724686412175662257193343786066603540554748910982247506434528521 : Int) * (4969476528205319817241 : Int) * (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 : Int) = (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561 : Int) * 12118089818449477531081768516876050546497924128270226465706054806344969 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP3 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561) (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561 : Int) * 2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 = (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561 : Int) * 2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP3 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 3 q11EdgeS001G039082F04LogP3 q11EdgeS001G039082F04LogP4 q11EdgeS001G039082F04LogP3_exact hBridge19
theorem q11EdgeS001G039082F04LogP5_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F04LogP5 := by
  have hBridge1 : q11EdgeS001G039082F04LogP5 = N3.frac (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201) (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP4 = N3.frac (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561) (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609877448556665297185084764074527718623225398853260144986070437289672620455463722030561 : Int) * (4969476528205319817241 : Int) * (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 : Int) = (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201 : Int) * 2783420935823909866644641239452664017847506153375310262240268470274333504967833105263132022241 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP4 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201) (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201 : Int) * 639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 = (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201 : Int) * 639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP4 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 4 q11EdgeS001G039082F04LogP4 q11EdgeS001G039082F04LogP5 q11EdgeS001G039082F04LogP4_exact hBridge19
theorem q11EdgeS001G039082F04LogP6_exact : (q11EdgeS001G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F04LogP6 := by
  have hBridge1 : q11EdgeS001G039082F04LogP6 = N3.frac (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441) (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961) := rfl
  have hBridge2 : q11EdgeS001G039082F04LogP5 = N3.frac (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201) (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449) := rfl
  have hBridge3 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hInt4 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge8 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge10 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge9.trans hBridge8
  have hInt11 : (639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3030771665684095598590485104809231695894382728945823717816654629011293168832748169795026757759428409936702201 : Int) * (4969476528205319817241 : Int) * (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 : Int) = (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441 : Int) * 639327833186017954336474833736386427169957704584687965080713266918083137767826287997823212764904847234140846041459449 * 229691393406428104280089 := rfl
  have hBridge15 : (q11EdgeS001G039082F04LogP5 * (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441) (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441 : Int) * 146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 = (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441 : Int) * 146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 := rfl
  have hBridge19 : (q11EdgeS001G039082F04LogP5 * (q11EdgeS001G039082F04LogY ^ 2)) = q11EdgeS001G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04LogY ^ 2) 5 q11EdgeS001G039082F04LogP5 q11EdgeS001G039082F04LogP6 q11EdgeS001G039082F04LogP5_exact hBridge19
def q11EdgeS001G039082F04LogPositive : QI := ⟨((530865333497 : Rat) / 137438953472), ((2123461334023 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082F04LogPositive_exact : logPos q11EdgeS001G039082F04LogArgument q11EdgeS001G039082F04LogK = q11EdgeS001G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082F04LogArgument q11EdgeS001G039082F04LogK q11EdgeS001G039082F04LogDown q11EdgeS001G039082F04LogUp q11EdgeS001G039082F04LogY q11EdgeS001G039082F04LogH0 q11EdgeS001G039082F04LogP6 q11EdgeS001G039082F04LogPositive
    q11EdgeS001G039082F04LogDown_exact q11EdgeS001G039082F04LogUp_exact q11EdgeS001G039082F04LogY_exact q11EdgeS001G039082F04LogH0_exact q11EdgeS001G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04LogDown = N3.frac (204383392773) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082F04LogUp = N3.frac (817533571093) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F04LogY = N3.frac (-70494514171) (479261299717) := rfl
  have hBridge7 : q11EdgeS001G039082F04LogH0 = N3.frac (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492) (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785) := rfl
  have hBridge8 : q11EdgeS001G039082F04LogP6 = N3.frac (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441) (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204383392773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204383392772 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479261299717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479261299716 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70494514171 : Int) * 1 < (0 : Int) * 479261299717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70494514170 rfl
  have hBridge16 : q11EdgeS001G039082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082F04LogY) = N3.frac (70494514171) (479261299717) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70494514171) (479261299717))
  have hInt18 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70494514171 : Int) * (2231457719769746195034427080228030992983308417431900872812256718043647392815537371691340208345724905323889743887083860492 : Int) * (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) = (-157305527848295720002927749640001084746289036799116719505930899832617852529362102837675276555209796805622578895289593827318681032132 : Int) * 479261299717 * 2215270941989552211775885298896578970143903446385943799004671469871158072365518087912457432230395295666298031533656990785 := rfl
  have hBridge22 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0) = N3.frac (-157305527848295720002927749640001084746289036799116719505930899832617852529362102837675276555209796805622578895289593827318681032132) (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-157305527848295720002927749640001084746289036799116719505930899832617852529362102837675276555209796805622578895289593827318681032132 : Int) * (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) = (-314611055696591440005855499280002169492578073598233439011861799665235705058724205675350553110419593611245157790579187654637362064264 : Int) * 1 * 1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) = N3.frac (-314611055696591440005855499280002169492578073598233439011861799665235705058724205675350553110419593611245157790579187654637362064264) (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70378611673389831120728762565703740134061619665669348653642073412291965825129430597955836255607127948769576051688775715933364338441321454658591163398037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70494514171 : Int) * (15061348654966853624600985272026067729381733120515516301261223952686487933415698557481155655335513484210674173368265052287562447441 : Int) * (70378611673389831120728762565703740134061619665669348653642073412291965825129430597955836255607127948769576051688775715933364338441321454658591163398037 : Int) = (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 479261299717 * 146848100848008891309845545230524620774304304029550198803877508310788500296357281887406613114272317543913188727352298476372001676861031610961 := rfl
  have hBridge32 : ((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) = N3.frac (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411) (70378611673389831120728762565703740134061619665669348653642073412291965825129430597955836255607127948769576051688775715933364338441321454658591163398037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479261299717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70494514171 : Int) * (-70494514171 : Int) * (229691393406428104280089 : Int) = (4969476528205319817241 : Int) * 479261299717 * 479261299717 := rfl
  have hBridge37 : (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) = N3.frac (4969476528205319817241) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082F04LogY ^ 2) = (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogY) := pow_two q11EdgeS001G039082F04LogY
  have hBridge39 : (q11EdgeS001G039082F04LogY ^ 2) = N3.frac (4969476528205319817241) (229691393406428104280089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229691393406428104280089 - (4969476528205319817241 : Int) * 1) * (229691393406428104280089 : Int) = (224721916878222784462848 : Int) * 1 * 229691393406428104280089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2)) = N3.frac (224721916878222784462848) (229691393406428104280089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (70378611673389831120728762565703740134061619665669348653642073412291965825129430597955836255607127948769576051688775715933364338441321454658591163398037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229691393406428104280089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (68855938779069709017774745017975763895375764967398794777131625673924831991954315093033246131990620389819608620728099367293234732951196969741356246237184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224721916878222784462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 229691393406428104280089 * (68855938779069709017774745017975763895375764967398794777131625673924831991954315093033246131990620389819608620728099367293234732951196969741356246237184 : Int) = (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 70378611673389831120728762565703740134061619665669348653642073412291965825129430597955836255607127948769576051688775715933364338441321454658591163398037 * (224721916878222784462848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))) = N3.frac (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411) (68855938779069709017774745017975763895375764967398794777131625673924831991954315093033246131990620389819608620728099367293234732951196969741356246237184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68855938779069709017774745017975763895375764967398794777131625673924831991954315093033246131990620389819608620728099367293234732951196969741356246237184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * (34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 : Int) = (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 1 * 68855938779069709017774745017975763895375764967398794777131625673924831991954315093033246131990620389819608620728099367293234732951196969741356246237184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2)))) = N3.frac (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411) (34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G039082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G039082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817533571093 : Int) * 274877906944 - (204383392773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817533571092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204383392773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (817533571092 : Int) = (1 : Int) * 1099511627776 * (204383392773 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) / q11EdgeS001G039082F04LogDown) = N3.frac (1) (817533571092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-314611055696591440005855499280002169492578073598233439011861799665235705058724205675350553110419593611245157790579187654637362064264 : Int) * 34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 - (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845) * (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) = (-1683333321775647991556706760901496276861306395301387693127255527921626592313429252887388285718108010575056817121423932490293529417601123677011368495197431 : Int) * 1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 * 34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) = N3.frac (-1683333321775647991556706760901496276861306395301387693127255527921626592313429252887388285718108010575056817121423932490293529417601123677011368495197431) (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1683333321775647991556706760901496276861306395301387693127255527921626592313429252887388285718108010575056817121423932490293529417601123677011368495197431 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) * (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Int) = (2092521676429456332830551384160900230529708367805796967239998999077276747278353172034560906137298785705006668969776470607494057109385499337423976402485899276571721099961 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogK : Rat) * L2.lo)) = N3.frac (2092521676429456332830551384160900230529708367805796967239998999077276747278353172034560906137298785705006668969776470607494057109385499337423976402485899276571721099961) (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-314611055696591440005855499280002169492578073598233439011861799665235705058724205675350553110419593611245157790579187654637362064264 : Int) * 34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 + (1061742456191932652374716870479403921430306378532721114724640857105462257142393466394219585410506147072250955263972871530169626918177017186411 : Int) * 1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845) * (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) = (-1683333321425272981013368985617839709603103101229386588211457560062495109468626708030398441808015547389589788587581117253182481812645146794012952823681801 : Int) * 1061693630883215702850542821067487463196096504238683051510695459605040024293854539506997016286175695593712492106699100233682192107845 * 34427969389534854508887372508987881947687882483699397388565812836962415995977157546516623065995310194909804310364049683646617366475598484870678123118592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) = N3.frac (-1683333321425272981013368985617839709603103101229386588211457560062495109468626708030398441808015547389589788587581117253182481812645146794012952823681801) (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817533571092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1683333321425272981013368985617839709603103101229386588211457560062495109468626708030398441808015547389589788587581117253182481812645146794012952823681801 : Int) * 817533571092 + (1 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) * (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) = (-1683333321418324501892584365367848493767167956904331749170596502410155421250387719868702212107499445068647001555984855985639730150906036740282234987434761 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 * 817533571092 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) / q11EdgeS001G039082F04LogDown)) = N3.frac (-1683333321418324501892584365367848493767167956904331749170596502410155421250387719868702212107499445068647001555984855985639730150906036740282234987434761) (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1683333321418324501892584365367848493767167956904331749170596502410155421250387719868702212107499445068647001555984855985639730150906036740282234987434761 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680) * (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Int) = (2092521676463533356307934624405697678598130393217493777684341615079391384126585602275886176355826193492087555085878158381924761753965910878746616316099553651650110395719 : Int) * 5680614949273250993966416463983000521368500609810400569113359118098798639336230995175242805889226182160117711210068197801691865468473750003661890314567680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) / q11EdgeS001G039082F04LogDown)) + ((q11EdgeS001G039082F04LogK : Rat) * L2.hi)) = N3.frac (2092521676463533356307934624405697678598130393217493777684341615079391384126585602275886176355826193492087555085878158381924761753965910878746616316099553651650110395719) (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246922667976 : Int) * 541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 ≤ (2092521676429456332830551384160900230529708367805796967239998999077276747278353172034560906137298785705006668969776470607494057109385499337423976402485899276571721099961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286193228049471952509738058951882915901266197781020309712734142719801112417961604624868034623746433995049248369786292574475820988088943788882730502553887428004320116736 rfl
  have hInt115 : (2092521676429456332830551384160900230529708367805796967239998999077276747278353172034560906137298785705006668969776470607494057109385499337423976402485899276571721099961 : Int) * 1099511627776 < ((4246922667976 : Int)+1) * 541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255552429802057263681211997504015418732418018700226692804332728741952603033873168932341247859280660098284731352243221528621318891945860555643740665446112571995679883263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogK : Rat) * L2.lo))) = N3.frac (4246922667976) 1099511627776 := root129_rdn_cert (4246922667976 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246922668046 : Int)-1) * 541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 < (2092521676463533356307934624405697678598130393217493777684341615079391384126585602275886176355826193492087555085878158381924761753965910878746616316099553651650110395719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373826389672570437872699004616426010322651862421444706766289831013944389273278590633552912937920058446449895954972594938064999589320343435413364232857749607097191890943 rfl
  have hInt119 : (2092521676463533356307934624405697678598130393217493777684341615079391384126585602275886176355826193492087555085878158381924761753965910878746616316099553651650110395719 : Int) * 1099511627776 ≤ (4246922668046 : Int) * 541745657851529216190950056455898334633684216481247002517066871461753715451834773557209282483027094093333979722029514103097139880034804344526471168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167919268178958778318251051839472324311032354059802295750777040447809326178556182923656369545107035646884083767056919165032140290714460909113106935142250392902808109056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) / q11EdgeS001G039082F04LogDown)) + ((q11EdgeS001G039082F04LogK : Rat) * L2.hi))) = N3.frac (4246922668046) 1099511627776 := root129_rup_cert (4246922668046 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082F04LogPositive.lo = N3.frac (530865333497) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G039082F04LogPositive.hi = N3.frac (2123461334023) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246922667976 : Int) * 137438953472 = (530865333497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogK : Rat) * L2.lo))) = q11EdgeS001G039082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246922668046 : Int) * 549755813888 = (2123461334023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082F04LogY * q11EdgeS001G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F04LogY) * q11EdgeS001G039082F04LogP6) / ((1 : Rat) - (q11EdgeS001G039082F04LogY ^ 2))))) + ((q11EdgeS001G039082F04LogUp - q11EdgeS001G039082F04LogDown) / q11EdgeS001G039082F04LogDown)) + ((q11EdgeS001G039082F04LogK : Rat) * L2.hi))) = q11EdgeS001G039082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082F04LogValue : QI := ⟨((530865333497 : Rat) / 137438953472), ((2123461334023 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082F04LogValue_exact : logI q11EdgeS001G039082F04LogArgument = q11EdgeS001G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082F04LogArgument q11EdgeS001G039082F04LogK q11EdgeS001G039082F04LogPositive q11EdgeS001G039082F04LogValue q11EdgeS001G039082F04LogK_exact q11EdgeS001G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04LogArgument = N3.frac (1198552890674046742020493422906415543782399721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (1198552890674046742020493422906415543782399721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198552890674046742020493422906415543782399720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F04LogPositive.lo = N3.frac (530865333497) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G039082F04LogPositive.hi = N3.frac (2123461334023) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G039082F04LogValue.lo = N3.frac (530865333497) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G039082F04LogValue.hi = N3.frac (2123461334023) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530865333497 : Int) * 137438953472 = (530865333497 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G039082F04LogPositive.lo = q11EdgeS001G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123461334023 : Int) * 549755813888 = (2123461334023 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G039082F04LogPositive.hi = q11EdgeS001G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082F04AtanMagnitude : Rat := ((388910837309504022901 : Rat) / 7854367950000000000)
def q11EdgeS001G039082F04AtanReduced : Rat := ((7854367950000000000 : Rat) / 388910837309504022901)
def q11EdgeS001G039082F04AtanRatio : Rat := ((7854367950000000000 : Rat) / 388910837309504022901)
def q11EdgeS001G039082F04AtanDown : Rat := ((5551380973 : Rat) / 274877906944)
def q11EdgeS001G039082F04AtanUp : Rat := ((22205523893 : Rat) / 1099511627776)
def q11EdgeS001G039082F04AtanIndex : Nat := 0
theorem q11EdgeS001G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082F04AtanArgument = q11EdgeS001G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082F04AtanArgument = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7854367950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7854367949999999999 rfl
  have hInt5 : (0 : Int) * 7854367950000000000 ≤ (388910837309504022901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388910837309504022901 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082F04AtanMagnitude = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hInt8 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (388910837309504022901 : Int) * 7854367950000000000 = (388910837309504022901 : Int) * 7854367950000000000 := rfl
  have hBridge11 : q11EdgeS001G039082F04AtanArgument = q11EdgeS001G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082F04AtanMagnitude = q11EdgeS001G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G039082F04AtanMagnitude = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7854367950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7854367949999999999 rfl
  have hInt5 : (1 : Int) * 7854367950000000000 < (388910837309504022901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381056469359504022900 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7854367950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7854367950000000000 * (388910837309504022901 : Int) = (7854367950000000000 : Int) * 1 * (388910837309504022901 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082F04AtanMagnitude) = N3.frac (7854367950000000000) (388910837309504022901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082F04AtanReduced = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hInt14 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7854367950000000000 : Int) * 388910837309504022901 = (7854367950000000000 : Int) * 388910837309504022901 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082F04AtanMagnitude) = q11EdgeS001G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082F04AtanIndex_exact : atIdx q11EdgeS001G039082F04AtanReduced = q11EdgeS001G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G039082F04AtanReduced = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (388910837309504022901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388910837309504022900 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7854367950000000000 : Int) * 8 < (1 : Int) * 388910837309504022901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326075893709504022900 rfl
  have hBridge13 : q11EdgeS001G039082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082F04AtanIndex]
theorem q11EdgeS001G039082F04AtanRatio_exact : (q11EdgeS001G039082F04AtanReduced - (q11EdgeS001G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082F04AtanReduced * ((q11EdgeS001G039082F04AtanIndex : Rat) / 4)) = q11EdgeS001G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G039082F04AtanReduced = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7854367950000000000 : Int) * 1 - (0 : Int) * 388910837309504022901) * (388910837309504022901 : Int) = (7854367950000000000 : Int) * 388910837309504022901 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082F04AtanReduced - ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7854367950000000000) (388910837309504022901) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7854367950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 388910837309504022901 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082F04AtanReduced * ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082F04AtanReduced * ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7854367950000000000 : Int) * 1 * (388910837309504022901 : Int) = (7854367950000000000 : Int) * 388910837309504022901 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F04AtanReduced - ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F04AtanReduced * ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7854367950000000000) (388910837309504022901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082F04AtanRatio = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hInt35 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (388910837309504022901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7854367950000000000 : Int) * 388910837309504022901 = (7854367950000000000 : Int) * 388910837309504022901 := rfl
  have hBridge38 : ((q11EdgeS001G039082F04AtanReduced - ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F04AtanReduced * ((q11EdgeS001G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082F04AtanDown_exact : rdn q11EdgeS001G039082F04AtanRatio = q11EdgeS001G039082F04AtanDown := by
  have hBridge1 : q11EdgeS001G039082F04AtanRatio = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hInt2 : 0 < (388910837309504022901 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22205523892 : Int) * 388910837309504022901 ≤ (7854367950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122227600001729349308 rfl
  have hInt4 : (7854367950000000000 : Int) * 1099511627776 < ((22205523892 : Int)+1) * 388910837309504022901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266683237307774673592 rfl
  have hBridge5 : (rdn q11EdgeS001G039082F04AtanRatio) = N3.frac (22205523892) 1099511627776 := root129_rdn_cert (22205523892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22205523892 : Int) * 274877906944 = (5551380973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082F04AtanRatio) = q11EdgeS001G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082F04AtanUp_exact : rup q11EdgeS001G039082F04AtanRatio = q11EdgeS001G039082F04AtanUp := by
  have hBridge1 : q11EdgeS001G039082F04AtanRatio = N3.frac (7854367950000000000) (388910837309504022901) := rfl
  have hInt2 : 0 < (388910837309504022901 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22205523893 : Int)-1) * 388910837309504022901 < (7854367950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122227600001729349307 rfl
  have hInt4 : (7854367950000000000 : Int) * 1099511627776 ≤ (22205523893 : Int) * 388910837309504022901 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266683237307774673593 rfl
  have hBridge5 : (rup q11EdgeS001G039082F04AtanRatio) = N3.frac (22205523893) 1099511627776 := root129_rup_cert (22205523893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F04AtanUp = N3.frac (22205523893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22205523893 : Int) * 1099511627776 = (22205523893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082F04AtanRatio) = q11EdgeS001G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082F04AtanH0 : Rat := ((8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G039082F04AtanH1 : Rat := ((37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G039082F04AtanH2 : Rat := ((298844826601846574701621263717459303713061556768023912017297250649994653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G039082F04AtanH3 : Rat := ((565010849377222942862912182002401126874185514799 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G039082F04AtanH4 : Rat := ((830859140508691079769935 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F04AtanP1 : Rat := ((30817830707386426729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G039082F04AtanP2 : Rat := ((949738689509129786879112860422885639441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G039082F04AtanP3 : Rat := ((29268886149547403118123249646039172765789229369177259018489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G039082F04AtanP4 : Rat := ((902003578350519233902049238969713667365986757281046987314644886565423454792481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G039082F04AtanP5 : Rat := ((27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G039082F04AtanP6 : Rat := ((856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G039082F04AtanH6_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 6 0 = q11EdgeS001G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082F04AtanH5_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 5 1 = q11EdgeS001G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-30817830707386426729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH6)) = q11EdgeS001G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 5 0 q11EdgeS001G039082F04AtanH6 q11EdgeS001G039082F04AtanH5 q11EdgeS001G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6228b67a260e9de8 : q11EdgeS001G039082F04AtanH4 = N3.frac (830859140508691079769935) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanH4_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 4 2 = q11EdgeS001G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH4 = N3.frac (830859140508691079769935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6228b67a260e9de8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-30817830707386426729 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-30817830707386426729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH5) = N3.frac (-30817830707386426729) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-30817830707386426729 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830859140508691079769935 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH5)) = N3.frac (830859140508691079769935) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830859140508691079769935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830859140508691079769935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH5)) = q11EdgeS001G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 4 1 q11EdgeS001G039082F04AtanH5 q11EdgeS001G039082F04AtanH4 q11EdgeS001G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a678035b134b744 : q11EdgeS001G039082F04AtanH3 = N3.frac (565010849377222942862912182002401126874185514799) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanH3_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 3 3 = q11EdgeS001G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH3 = N3.frac (565010849377222942862912182002401126874185514799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a678035b134b744
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH4 = N3.frac (830859140508691079769935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6228b67a260e9de8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-30817830707386426729 : Int) * (830859140508691079769935 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-25605276333881433738437414228421019054592615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH4) = N3.frac (-25605276333881433738437414228421019054592615) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-25605276333881433738437414228421019054592615 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565010849377222942862912182002401126874185514799 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH4)) = N3.frac (565010849377222942862912182002401126874185514799) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565010849377222942862912182002401126874185514799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565010849377222942862912182002401126874185514799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH4)) = q11EdgeS001G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 3 2 q11EdgeS001G039082F04AtanH4 q11EdgeS001G039082F04AtanH3 q11EdgeS001G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_093d6dd52f7ca786 : q11EdgeS001G039082F04AtanH2 = N3.frac (298844826601846574701621263717459303713061556768023912017297250649994653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanH2_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 2 4 = q11EdgeS001G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH2 = N3.frac (298844826601846574701621263717459303713061556768023912017297250649994653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_093d6dd52f7ca786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH3 = N3.frac (565010849377222942862912182002401126874185514799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a678035b134b744
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-30817830707386426729 : Int) * (565010849377222942862912182002401126874185514799 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-17412408703943868329319913482872239245420117821191130635915958662471 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH3) = N3.frac (-17412408703943868329319913482872239245420117821191130635915958662471) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-17412408703943868329319913482872239245420117821191130635915958662471 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298844826601846574701621263717459303713061556768023912017297250649994653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH3)) = N3.frac (298844826601846574701621263717459303713061556768023912017297250649994653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298844826601846574701621263717459303713061556768023912017297250649994653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298844826601846574701621263717459303713061556768023912017297250649994653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH3)) = q11EdgeS001G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 2 3 q11EdgeS001G039082F04AtanH3 q11EdgeS001G039082F04AtanH2 q11EdgeS001G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4fb840e51dfbeaf : q11EdgeS001G039082F04AtanH1 = N3.frac (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanH1_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 1 5 = q11EdgeS001G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH1 = N3.frac (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4fb840e51dfbeaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH2 = N3.frac (298844826601846574701621263717459303713061556768023912017297250649994653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_093d6dd52f7ca786
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-30817830707386426729 : Int) * (298844826601846574701621263717459303713061556768023912017297250649994653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-9209749273993959461564716900897863957926411740071286923434444818342708894598580228626280037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH2) = N3.frac (-9209749273993959461564716900897863957926411740071286923434444818342708894598580228626280037) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-9209749273993959461564716900897863957926411740071286923434444818342708894598580228626280037 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH2)) = N3.frac (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH2)) = q11EdgeS001G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 1 4 q11EdgeS001G039082F04AtanH2 q11EdgeS001G039082F04AtanH1 q11EdgeS001G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a61faaf9ab295863 : q11EdgeS001G039082F04AtanH0 = N3.frac (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanH0_exact : hsum (-q11EdgeS001G039082F04AtanDown ^ 2) 0 6 = q11EdgeS001G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge8 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (-30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F04AtanH0 = N3.frac (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a61faaf9ab295863
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F04AtanH1 = N3.frac (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4fb840e51dfbeaf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-30817830707386426729 : Int) * (37635215093387308914779311604904410552273209503206430624832441059250623710731863750040557228443 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1159835687384084534381729802619995304457935096208747372532482174803660904173106229831088013355103345346325534252947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH1) = N3.frac (-1159835687384084534381729802619995304457935096208747372532482174803660904173106229831088013355103345346325534252947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1159835687384084534381729802619995304457935096208747372532482174803660904173106229831088013355103345346325534252947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH1)) = N3.frac (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F04AtanDown ^ 2)) * q11EdgeS001G039082F04AtanH1)) = q11EdgeS001G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F04AtanDown ^ 2) 0 5 q11EdgeS001G039082F04AtanH1 q11EdgeS001G039082F04AtanH0 q11EdgeS001G039082F04AtanH1_exact hBridge33
theorem q11EdgeS001G039082F04AtanP0_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecd3e587b0f0d012 : q11EdgeS001G039082F04AtanP1 = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP1_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP1 = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecd3e587b0f0d012
  have hBridge2 : q11EdgeS001G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP0 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30817830707386426729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (30817830707386426729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP0 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 0 q11EdgeS001G039082F04AtanP0 q11EdgeS001G039082F04AtanP1 q11EdgeS001G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1def6f9c01693af1 : q11EdgeS001G039082F04AtanP2 = N3.frac (949738689509129786879112860422885639441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP2_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP2 = N3.frac (949738689509129786879112860422885639441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1def6f9c01693af1
  have hBridge2 : q11EdgeS001G039082F04AtanP1 = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecd3e587b0f0d012
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30817830707386426729 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (949738689509129786879112860422885639441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP1 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (949738689509129786879112860422885639441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (949738689509129786879112860422885639441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (949738689509129786879112860422885639441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP1 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 1 q11EdgeS001G039082F04AtanP1 q11EdgeS001G039082F04AtanP2 q11EdgeS001G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f717f94420a721aa : q11EdgeS001G039082F04AtanP3 = N3.frac (29268886149547403118123249646039172765789229369177259018489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP3_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP3 = N3.frac (29268886149547403118123249646039172765789229369177259018489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f717f94420a721aa
  have hBridge2 : q11EdgeS001G039082F04AtanP2 = N3.frac (949738689509129786879112860422885639441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1def6f9c01693af1
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (949738689509129786879112860422885639441 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (29268886149547403118123249646039172765789229369177259018489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP2 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (29268886149547403118123249646039172765789229369177259018489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29268886149547403118123249646039172765789229369177259018489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (29268886149547403118123249646039172765789229369177259018489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP2 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 2 q11EdgeS001G039082F04AtanP2 q11EdgeS001G039082F04AtanP3 q11EdgeS001G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ec360be56a2a8fb : q11EdgeS001G039082F04AtanP4 = N3.frac (902003578350519233902049238969713667365986757281046987314644886565423454792481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP4_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP4 = N3.frac (902003578350519233902049238969713667365986757281046987314644886565423454792481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ec360be56a2a8fb
  have hBridge2 : q11EdgeS001G039082F04AtanP3 = N3.frac (29268886149547403118123249646039172765789229369177259018489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f717f94420a721aa
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29268886149547403118123249646039172765789229369177259018489 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (902003578350519233902049238969713667365986757281046987314644886565423454792481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP3 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (902003578350519233902049238969713667365986757281046987314644886565423454792481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (902003578350519233902049238969713667365986757281046987314644886565423454792481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (902003578350519233902049238969713667365986757281046987314644886565423454792481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP3 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 3 q11EdgeS001G039082F04AtanP3 q11EdgeS001G039082F04AtanP4 q11EdgeS001G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f2df8b80f754d272 : q11EdgeS001G039082F04AtanP5 = N3.frac (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP5_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP5 = N3.frac (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2df8b80f754d272
  have hBridge2 : q11EdgeS001G039082F04AtanP4 = N3.frac (902003578350519233902049238969713667365986757281046987314644886565423454792481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ec360be56a2a8fb
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (902003578350519233902049238969713667365986757281046987314644886565423454792481 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP4 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP4 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 4 q11EdgeS001G039082F04AtanP4 q11EdgeS001G039082F04AtanP5 q11EdgeS001G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80af189b1fc0dd13 : q11EdgeS001G039082F04AtanP6 = N3.frac (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanP6_exact : (q11EdgeS001G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G039082F04AtanP6 = N3.frac (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_80af189b1fc0dd13
  have hBridge2 : q11EdgeS001G039082F04AtanP5 = N3.frac (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2df8b80f754d272
  have hBridge3 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5551380973 : Int) * (5551380973 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (30817830707386426729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F04AtanDown ^ 2) = (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanDown) := pow_two q11EdgeS001G039082F04AtanDown
  have hBridge10 : (q11EdgeS001G039082F04AtanDown ^ 2) = N3.frac (30817830707386426729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27797793575063070348268974829955177694961096278438037983248534576999741426873799904649404806624649 : Int) * (30817830707386426729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F04AtanP5 * (q11EdgeS001G039082F04AtanDown ^ 2)) = N3.frac (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F04AtanP5 * (q11EdgeS001G039082F04AtanDown ^ 2)) = q11EdgeS001G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F04AtanDown ^ 2) 5 q11EdgeS001G039082F04AtanP5 q11EdgeS001G039082F04AtanP6 q11EdgeS001G039082F04AtanP5_exact hBridge19
def q11EdgeS001G039082F04AtanSeries : QI := ⟨((46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Rat) / (45045 * 2 ^ 494)), ((46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G039082F04AtanShifted : QI := ⟨((46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Rat) / (45045 * 2 ^ 494)), ((46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G039082F04AtanPositive : QI := ⟨((68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G039082F04AtanValue : QI := ⟨((426226580135 : Rat) / 274877906944), ((852453160271 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1a538b6b33f386e7 : q11EdgeS001G039082F04AtanSeries.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ede01a35da666dc : q11EdgeS001G039082F04AtanSeries.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanSeries_exact : atser q11EdgeS001G039082F04AtanRatio = q11EdgeS001G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082F04AtanRatio q11EdgeS001G039082F04AtanDown q11EdgeS001G039082F04AtanUp q11EdgeS001G039082F04AtanH0 q11EdgeS001G039082F04AtanP6 q11EdgeS001G039082F04AtanSeries
    q11EdgeS001G039082F04AtanDown_exact q11EdgeS001G039082F04AtanUp_exact q11EdgeS001G039082F04AtanH0_exact q11EdgeS001G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04AtanDown = N3.frac (5551380973) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082F04AtanUp = N3.frac (22205523893) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F04AtanH0 = N3.frac (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a61faaf9ab295863
  have hBridge7 : q11EdgeS001G039082F04AtanP6 = N3.frac (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_80af189b1fc0dd13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5551380973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5551380973 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5551380973 : Int) * (8531837131219295319874797891884731369358123100663964546655019808182160460235691566804570947810159440116839048616566893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (47363478314985700329220901759229408833070919804017696451047247758080555296985341259455453569101895131960953191393431422381926889 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) = N3.frac (47363478314985700329220901759229408833070919804017696451047247758080555296985341259455453569101895131960953191393431422381926889) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5551380973 : Int) * (856667696435167809285213635053381249357136462593308765174119924746858375286804794428710734711824686366517683643843121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) = N3.frac (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat)) = N3.frac (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((47363478314985700329220901759229408833070919804017696451047247758080555296985341259455453569101895131960953191393431422381926889 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) - ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat))) = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((47363478314985700329220901759229408833070919804017696451047247758080555296985341259455453569101895131960953191393431422381926889 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4755688750173930504528027703875506506996175840205020516101734382259901426092861553756721177600074202006778773248464010516336733 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (46522882121416840207059675086265931870995444706429921479680879682860658338648241056885288919447890060901250960837511886899225008556672729096671028902597 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) + ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat))) = N3.frac (46522882121416840207059675086265931870995444706429921479680879682860658338648241056885288919447890060901250960837511886899225008556672729096671028902597) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22205523893 : Int) * 274877906944 - (5551380973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G039082F04AtanUp - q11EdgeS001G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((46522882121416840207059675086265931870995444706429921479680879682860658338648241056885288919447890060901250960837511886899225008556672729096671028902597 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) + ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F04AtanUp - q11EdgeS001G039082F04AtanDown)) = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082F04AtanSeries.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a538b6b33f386e7
  have hBridge52 : q11EdgeS001G039082F04AtanSeries.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ede01a35da666dc
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) - ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat))) = q11EdgeS001G039082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanH0) + ((q11EdgeS001G039082F04AtanDown * q11EdgeS001G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F04AtanUp - q11EdgeS001G039082F04AtanDown)) = q11EdgeS001G039082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26f9bc463ceb7e56 : q11EdgeS001G039082F04AtanShifted.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10c1bdbee71a61bc : q11EdgeS001G039082F04AtanShifted.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanShifted_exact : atanS q11EdgeS001G039082F04AtanReduced = q11EdgeS001G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082F04AtanReduced q11EdgeS001G039082F04AtanRatio q11EdgeS001G039082F04AtanIndex q11EdgeS001G039082F04AtanSeries q11EdgeS001G039082F04AtanShifted
    q11EdgeS001G039082F04AtanIndex_exact q11EdgeS001G039082F04AtanRatio_exact q11EdgeS001G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04AtanSeries.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a538b6b33f386e7
  have hBridge5 : q11EdgeS001G039082F04AtanSeries.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ede01a35da666dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082F04AtanSeries.lo) = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082F04AtanSeries.hi) = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082F04AtanShifted.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f9bc463ceb7e56
  have hBridge17 : q11EdgeS001G039082F04AtanShifted.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10c1bdbee71a61bc
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082F04AtanSeries.lo) = q11EdgeS001G039082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082F04AtanSeries.hi) = q11EdgeS001G039082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a370bf568e76a7d1 : q11EdgeS001G039082F04AtanPositive.lo = N3.frac (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b429d9a377c2bd62 : q11EdgeS001G039082F04AtanPositive.hi = N3.frac (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F04AtanPositive_exact : atanP q11EdgeS001G039082F04AtanMagnitude = q11EdgeS001G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082F04AtanMagnitude q11EdgeS001G039082F04AtanReduced q11EdgeS001G039082F04AtanShifted q11EdgeS001G039082F04AtanPositive
    q11EdgeS001G039082F04AtanReduced_exact q11EdgeS001G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04AtanMagnitude = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7854367950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7854367949999999999 rfl
  have hInt7 : (1 : Int) * 7854367950000000000 < (388910837309504022901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381056469359504022900 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082F04AtanShifted.lo = N3.frac (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f9bc463ceb7e56
  have hBridge24 : q11EdgeS001G039082F04AtanShifted.hi = N3.frac (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10c1bdbee71a61bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (46522882123512229028556994278892766490279615218427347085579135172484960804062122447801641524646499717182945668721322945187497647597700961439771648391877 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F04AtanShifted.hi) = N3.frac (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (46522882121416840207026718163227226532599065474442064219587396184288037546471656037616227802565066530333716883076743372679318031658060873503792815342907 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F04AtanShifted.lo) = N3.frac (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082F04AtanPositive.lo = N3.frac (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a370bf568e76a7d1
  have hBridge46 : q11EdgeS001G039082F04AtanPositive.hi = N3.frac (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b429d9a377c2bd62
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F04AtanShifted.hi) = q11EdgeS001G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F04AtanShifted.lo) = q11EdgeS001G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082F04AtanValue_exact : atanI q11EdgeS001G039082F04AtanArgument = q11EdgeS001G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082F04AtanArgument q11EdgeS001G039082F04AtanMagnitude q11EdgeS001G039082F04AtanPositive q11EdgeS001G039082F04AtanValue
    q11EdgeS001G039082F04AtanMagnitude_exact q11EdgeS001G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04AtanArgument = N3.frac (388910837309504022901) (7854367950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7854367950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7854367949999999999 rfl
  have hInt7 : (0 : Int) * 7854367950000000000 ≤ (388910837309504022901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388910837309504022901 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F04AtanPositive.lo = N3.frac (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a370bf568e76a7d1
  have hBridge10 : q11EdgeS001G039082F04AtanPositive.hi = N3.frac (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b429d9a377c2bd62
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704906320540 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27244061877951440758167120210987765025971406931989681348916577254693388437698333397959086520808079089904593595076592337410618398232311485285175602331384978296052645888 rfl
  have hInt13 : (68138916888445671392053973270894541595553288687866900970161187236215810194726896491475926166600435236980634849423279248359886498794277933996585707154592667053594946063 : Int) * 1099511627776 < ((1704906320540 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16699426699856018636390394544022602549792844110617701616849274384783133429531773589015659858096607110374907690037083077691085996915670018346649703268615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G039082F04AtanPositive.lo) = N3.frac (1704906320540) 1099511627776 := root129_rdn_cert (1704906320540 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704906320542 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27244062120224480810517504529398982434862330744108585764336009530063614793978578285754727276591902456717371666528649922383500564318406259022138928426226466087675887615 rfl
  have hInt17 : (68138916888485637762313254390916481800044092118270090069735712741539414646054567348378322312811002756222782995106494764103032426239202849614574294152781495775367353841 : Int) * 1099511627776 ≤ (1704906320542 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16699426457582978584040010225611385140901920298498797201429842109412907073251528701220019102312783743562129618585025492718203830829575244609686377173773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G039082F04AtanPositive.hi) = N3.frac (1704906320542) 1099511627776 := root129_rup_cert (1704906320542 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082F04AtanValue.lo = N3.frac (426226580135) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G039082F04AtanValue.hi = N3.frac (852453160271) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704906320540 : Int) * 274877906944 = (426226580135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082F04AtanPositive.lo) = q11EdgeS001G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704906320542 : Int) * 549755813888 = (852453160271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082F04AtanPositive.hi) = q11EdgeS001G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082F04 : EV := ⟨⟨((1824889773873 : Rat) / 274877906944), ((7299559095735 : Rat) / 1099511627776)⟩, ⟨((530865333497 : Rat) / 274877906944), ((2123461334023 : Rat) / 1099511627776)⟩, ⟨((426226580135 : Rat) / 274877906944), ((852453160271 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G039082F04AtU_exact : edge q11EdgeS001G039082F04U q11EdgeS001G039082Y = q11EdgeS001G039082F04 := by
  refine q11Edge082_exact q11EdgeS001G039082F04U q11EdgeS001G039082Y q11EdgeS001G039082F04LogArgument q11EdgeS001G039082F04AtanArgument q11EdgeS001G039082F04LogValue q11EdgeS001G039082F04AtanValue q11EdgeS001G039082F04
    q11EdgeS001G039082F04LogArgument_exact q11EdgeS001G039082F04AtanArgument_exact q11EdgeS001G039082F04LogValue_exact q11EdgeS001G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F04U = N3.frac (34613064520545858038189) (5018636378809567805000) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (5018636378809567805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018636378809567804999 rfl
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (34613064520545858038189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34613064520545858038189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082F04LogValue.lo = N3.frac (530865333497) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G039082F04LogValue.hi = N3.frac (2123461334023) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530865333497 : Int) * (274877906944 : Int) = (530865333497 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) = N3.frac (530865333497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123461334023 : Int) * (1099511627776 : Int) = (2123461334023 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) = N3.frac (2123461334023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082F04AtanValue.lo = N3.frac (426226580135) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G039082F04AtanValue.hi = N3.frac (852453160271) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530865333497 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255987426553 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (255987426553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34613064520545858038189 : Int) * (255987426553 : Int) * (1379512263520189512599648337920000 : Int) = (8860509311727482994019271306632517 : Int) * 5018636378809567805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (8860509311727482994019271306632517) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (426226580135 : Int) * (2155487911750296113436950528 : Int) = (465545148047015796748828125 : Int) * 1003727275761913561 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.lo) = N3.frac (465545148047015796748828125) (2155487911750296113436950528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8860509311727482994019271306632517 : Int) * 2155487911750296113436950528 + (465545148047015796748828125 : Int) * 1379512263520189512599648337920000) * (1379512263520189512599648337920000 : Int) = (9158458206477573103938521306632517 : Int) * 1379512263520189512599648337920000 * 2155487911750296113436950528 := rfl
  have hBridge57 : ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.lo)) = N3.frac (9158458206477573103938521306632517) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123461334023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023949706247 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023949706247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34613064520545858038189 : Int) * (1023949706247 : Int) * (5518049054080758050398593351680000 : Int) = (35442037248121389234296190257866683 : Int) * 5018636378809567805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (35442037248121389234296190257866683) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (852453160271 : Int) * (4310975823500592226873901056 : Int) = (931090296095123841540703125 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.hi) = N3.frac (931090296095123841540703125) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35442037248121389234296190257866683 : Int) * 4310975823500592226873901056 + (931090296095123841540703125 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (36633832827123147751468290257866683 : Int) * 5518049054080758050398593351680000 * 4310975823500592226873901056 := rfl
  have hBridge77 : ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.hi)) = N3.frac (36633832827123147751468290257866683) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379512263520189512599648337920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7299559095492 : Int) * 1379512263520189512599648337920000 ≤ (9158458206477573103938521306632517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065804277167039421380827065352192 rfl
  have hInt80 : (9158458206477573103938521306632517 : Int) * 1099511627776 < ((7299559095492 : Int)+1) * 1379512263520189512599648337920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313707986353150091218821272567807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.lo))) = N3.frac (7299559095492) 1099511627776 := root129_rdn_cert (7299559095492 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7299559095735 : Int)-1) * 5518049054080758050398593351680000 < (36633832827123147751468290257866683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2443890449057231019794364794667007 rfl
  have hInt84 : (36633832827123147751468290257866683 : Int) * 1099511627776 ≤ (7299559095735 : Int) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3074158605023527030604228557012992 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.hi))) = N3.frac (7299559095735) 1099511627776 := root129_rup_cert (7299559095735 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082F04.g.lo = N3.frac (1824889773873) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7299559095492 : Int) * 274877906944 = (1824889773873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.lo))) = q11EdgeS001G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082F04.g.hi = N3.frac (7299559095735) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7299559095735 : Int) * 1099511627776 = (7299559095735 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F04AtanValue.hi))) = q11EdgeS001G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082F04.l.lo = N3.frac (530865333497) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530865333497 : Int) * 274877906944 = (530865333497 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.lo) = q11EdgeS001G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082F04.l.hi = N3.frac (2123461334023) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123461334023 : Int) * 1099511627776 = (2123461334023 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F04LogValue.hi) = q11EdgeS001G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082F04.a.lo = N3.frac (426226580135) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426226580135 : Int) * 274877906944 = (426226580135 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G039082F04AtanValue.lo = q11EdgeS001G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082F04.a.hi = N3.frac (852453160271) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852453160271 : Int) * 549755813888 = (852453160271 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G039082F04AtanValue.hi = q11EdgeS001G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082F04_exact : edge (q11EdgeS001G039082X + frequencyEdge 4) q11EdgeS001G039082Y = q11EdgeS001G039082F04 := by
  rw [q11EdgeS001G039082F04U_exact]
  exact q11EdgeS001G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
