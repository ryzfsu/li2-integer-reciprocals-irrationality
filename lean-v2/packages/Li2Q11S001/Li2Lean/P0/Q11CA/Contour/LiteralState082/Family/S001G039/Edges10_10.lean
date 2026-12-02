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
def q11EdgeS001G039082F01U : Rat := ((19557155384117154623189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082F01LogArgument : Rat := ((382970981889078882426338710404886556576529721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082F01AtanArgument : Rat := ((19557155384117154623189 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082F01U_exact : q11EdgeS001G039082X + frequencyEdge 1 = q11EdgeS001G039082F01U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 2 + (3 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (19557155384117154623189 : Int) * 5018636378809567805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G039082X + frequencyEdge 1) = N3.frac (19557155384117154623189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082F01U = N3.frac (19557155384117154623189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19557155384117154623189 : Int) * 5018636378809567805000 = (19557155384117154623189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X + frequencyEdge 1) = q11EdgeS001G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082F01LogArgument_exact : q11EdgeS001G039082F01U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082F01LogArgument := by
  have hBridge1 : q11EdgeS001G039082F01U = N3.frac (19557155384117154623189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19557155384117154623189 : Int) * (19557155384117154623189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (382482326718502609795336210404886556576529721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082F01U * q11EdgeS001G039082F01U) = N3.frac (382482326718502609795336210404886556576529721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01U ^ 2) = (q11EdgeS001G039082F01U * q11EdgeS001G039082F01U) := pow_two q11EdgeS001G039082F01U
  have hBridge8 : (q11EdgeS001G039082F01U ^ 2) = N3.frac (382482326718502609795336210404886556576529721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382482326718502609795336210404886556576529721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082F01U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082F01LogArgument = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 = (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082F01U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082F01AtanArgument_exact : q11EdgeS001G039082F01U / q11EdgeS001G039082Y = q11EdgeS001G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G039082F01U = N3.frac (19557155384117154623189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19557155384117154623189 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (19557155384117154623189 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082F01U / q11EdgeS001G039082Y) = N3.frac (19557155384117154623189) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082F01AtanArgument = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19557155384117154623189 : Int) * 699038747550000000000 = (19557155384117154623189 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082F01U / q11EdgeS001G039082Y) = q11EdgeS001G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082F01LogK : Int := 4
def q11EdgeS001G039082F01LogDown : Rat := ((1044898850555 : Rat) / 1099511627776)
def q11EdgeS001G039082F01LogUp : Rat := ((261224712639 : Rat) / 274877906944)
def q11EdgeS001G039082F01LogY : Rat := ((-54612777221 : Rat) / 2144410478331)
theorem q11EdgeS001G039082F01LogK_exact : logRed q11EdgeS001G039082F01LogArgument = q11EdgeS001G039082F01LogK := by
  have hBridge1 : q11EdgeS001G039082F01LogArgument = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6088190851693229094049662571536123750060681 : Int) * 382970981889078882426338710404886556576529721 + (-92572643521929163871933499338673682354318646 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082F01LogArgument.num = (382970981889078882426338710404886556576529721 : Int) ∧ q11EdgeS001G039082F01LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (6088190851693229094049662571536123750060681) (-92572643521929163871933499338673682354318646) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382970981889078882426338710404886556576529721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382970981889078882426338710404886556576529721 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382970981889078882426338710404886556576529721 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402987377643372988126665929774280288400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382970981889078882426338710404886556576529721 : Int) * 1 * (402987377643372988126665929774280288400000000 : Int) = (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082F01LogArgument / pow2z (4 : Int)) = N3.frac (382970981889078882426338710404886556576529721) (402987377643372988126665929774280288400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402987377643372988126665929774280288400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402987377643372988126665929774280288399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382970981889078882426338710404886556576529721 : Int) * 3 ≤ (4 : Int) * 402987377643372988126665929774280288400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463036564906255305227647587882461483870410837 rfl
  have hBridge42 : (q11EdgeS001G039082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402987377643372988126665929774280288400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402987377643372988126665929774280288399999999 rfl
  have hInt45 : (2 : Int) * 402987377643372988126665929774280288400000000 ≤ (382970981889078882426338710404886556576529721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342938190380490671025684271666099092929589163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382970981889078882426338710404886556576529721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G039082F01LogDown_exact : rdn (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK) = q11EdgeS001G039082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogArgument = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402987377643372988126665929774280288400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382970981889078882426338710404886556576529721 : Int) * 1 * (402987377643372988126665929774280288400000000 : Int) = (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK) = N3.frac (382970981889078882426338710404886556576529721) (402987377643372988126665929774280288400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402987377643372988126665929774280288400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044898850555 : Int) * 402987377643372988126665929774280288400000000 ≤ (382970981889078882426338710404886556576529721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99997487161703127571661894525811391953130496 rfl
  have hInt18 : (382970981889078882426338710404886556576529721 : Int) * 1099511627776 < ((1044898850555 : Int)+1) * 402987377643372988126665929774280288400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302989890481669860555004035248468896446869503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK)) = N3.frac (1044898850555) 1099511627776 := root129_rdn_cert (1044898850555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F01LogDown = N3.frac (1044898850555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044898850555 : Int) * 1099511627776 = (1044898850555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK)) = q11EdgeS001G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F01LogUp_exact : rup (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK) = q11EdgeS001G039082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogArgument = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402987377643372988126665929774280288400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382970981889078882426338710404886556576529721 : Int) * 1 * (402987377643372988126665929774280288400000000 : Int) = (382970981889078882426338710404886556576529721 : Int) * 25186711102710811757916620610892518025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK) = N3.frac (382970981889078882426338710404886556576529721) (402987377643372988126665929774280288400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402987377643372988126665929774280288400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044898850556 : Int)-1) * 402987377643372988126665929774280288400000000 < (382970981889078882426338710404886556576529721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99997487161703127571661894525811391953130495 rfl
  have hInt18 : (382970981889078882426338710404886556576529721 : Int) * 1099511627776 ≤ (1044898850556 : Int) * 402987377643372988126665929774280288400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302989890481669860555004035248468896446869504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK)) = N3.frac (1044898850556) 1099511627776 := root129_rup_cert (1044898850556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F01LogUp = N3.frac (261224712639) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044898850556 : Int) * 274877906944 = (261224712639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082F01LogArgument / pow2z q11EdgeS001G039082F01LogK)) = q11EdgeS001G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F01LogY_exact : logCoordinate q11EdgeS001G039082F01LogDown = q11EdgeS001G039082F01LogY := by
  have hBridge1 : q11EdgeS001G039082F01LogDown = N3.frac (1044898850555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044898850555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54612777221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082F01LogDown - (1 : Rat)) = N3.frac (-54612777221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044898850555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144410478331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082F01LogDown + (1 : Rat)) = N3.frac (2144410478331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54612777221 : Int) * 1099511627776 * (2144410478331 : Int) = (-54612777221 : Int) * 1099511627776 * (2144410478331 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082F01LogDown - (1 : Rat)) / (q11EdgeS001G039082F01LogDown + (1 : Rat))) = N3.frac (-54612777221) (2144410478331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082F01LogDown = ((q11EdgeS001G039082F01LogDown - (1 : Rat)) / (q11EdgeS001G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082F01LogDown = N3.frac (-54612777221) (2144410478331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt23 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54612777221 : Int) * 2144410478331 = (-54612777221 : Int) * 2144410478331 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082F01LogDown = q11EdgeS001G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082F01LogH0 : Rat := ((263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844 : Rat) / 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795)
def q11EdgeS001G039082F01LogH1 : Rat := ((19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289 : Rat) / 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595)
def q11EdgeS001G039082F01LogH2 : Rat := ((2496998318245475433937265082521252294301010996837525353634109550948585573664 : Rat) / 12479207291455715631033666522264241090604654126432837062023725967727317163395)
def q11EdgeS001G039082F01LogH3 : Rat := ((77575084804796765966996044583766837783131127543917 : Rat) / 542751650908446913361752634917696874258332237987839)
def q11EdgeS001G039082F01LogH4 : Rat := ((1874455640527992059790620 : Rat) / 16861153098444556808667057)
def q11EdgeS001G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F01LogP1 : Rat := ((2982555435790576482841 : Rat) / 4598496299575788220545561)
def q11EdgeS001G039082F01LogP2 : Rat := ((8895636927563915596986228756891245967431281 : Rat) / 21146168217212217403704648113676501594480476804721)
def q11EdgeS001G039082F01LogP3 : Rat := ((26531730273125139128496546077910834914219733013636281568343149321 : Rat) / 97240576297057524397664933939721359147568733452723405678106955592680393481)
def q11EdgeS001G039082F01LogP4 : Rat := ((79132356347038780145841893681066481473285064511759441168610808926695391992973457300961 : Rat) / 447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841)
def q11EdgeS001G039082F01LogP5 : Rat := ((236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201 : Rat) / 2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801)
def q11EdgeS001G039082F01LogP6 : Rat := ((703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041 : Rat) / 9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361)
theorem q11EdgeS001G039082F01LogH6_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 6 0 = q11EdgeS001G039082F01LogH6 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082F01LogH5_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 5 1 = q11EdgeS001G039082F01LogH5 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4598496299575788220545561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH6)) = q11EdgeS001G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 5 0 q11EdgeS001G039082F01LogH6 q11EdgeS001G039082F01LogH5 q11EdgeS001G039082F01LogH6_exact hBridge32
theorem q11EdgeS001G039082F01LogH4_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 4 2 = q11EdgeS001G039082F01LogH4 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH4 = N3.frac (1874455640527992059790620) (16861153098444556808667057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50583459295333670426001171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (1 : Int) * (50583459295333670426001171 : Int) = (2982555435790576482841 : Int) * 4598496299575788220545561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH5) = N3.frac (2982555435790576482841) (50583459295333670426001171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50583459295333670426001171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16861153098444556808667057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50583459295333670426001171 + (2982555435790576482841 : Int) * 9) * (16861153098444556808667057 : Int) = (1874455640527992059790620 : Int) * 9 * 50583459295333670426001171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH5)) = N3.frac (1874455640527992059790620) (16861153098444556808667057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16861153098444556808667057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16861153098444556808667057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1874455640527992059790620 : Int) * 16861153098444556808667057 = (1874455640527992059790620 : Int) * 16861153098444556808667057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH5)) = q11EdgeS001G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 4 1 q11EdgeS001G039082F01LogH5 q11EdgeS001G039082F01LogH4 q11EdgeS001G039082F01LogH5_exact hBridge32
theorem q11EdgeS001G039082F01LogH3_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 3 3 = q11EdgeS001G039082F01LogH3 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH3 = N3.frac (77575084804796765966996044583766837783131127543917) (542751650908446913361752634917696874258332237987839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH4 = N3.frac (1874455640527992059790620) (16861153098444556808667057) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16861153098444556808667057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77535950129778130480250376416813839179761748283977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (1874455640527992059790620 : Int) * (77535950129778130480250376416813839179761748283977 : Int) = (5590667859805069535095452421856943338482751420 : Int) * 4598496299575788220545561 * 16861153098444556808667057 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH4) = N3.frac (5590667859805069535095452421856943338482751420) (77535950129778130480250376416813839179761748283977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77535950129778130480250376416813839179761748283977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (542751650908446913361752634917696874258332237987839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77535950129778130480250376416813839179761748283977 + (5590667859805069535095452421856943338482751420 : Int) * 7) * (542751650908446913361752634917696874258332237987839 : Int) = (77575084804796765966996044583766837783131127543917 : Int) * 7 * 77535950129778130480250376416813839179761748283977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH4)) = N3.frac (77575084804796765966996044583766837783131127543917) (542751650908446913361752634917696874258332237987839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (542751650908446913361752634917696874258332237987839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (542751650908446913361752634917696874258332237987839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77575084804796765966996044583766837783131127543917 : Int) * 542751650908446913361752634917696874258332237987839 = (77575084804796765966996044583766837783131127543917 : Int) * 542751650908446913361752634917696874258332237987839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH4)) = q11EdgeS001G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 3 2 q11EdgeS001G039082F01LogH4 q11EdgeS001G039082F01LogH3 q11EdgeS001G039082F01LogH4_exact hBridge32
theorem q11EdgeS001G039082F01LogH2_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 2 4 = q11EdgeS001G039082F01LogH2 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH2 = N3.frac (2496998318245475433937265082521252294301010996837525353634109550948585573664) (12479207291455715631033666522264241090604654126432837062023725967727317163395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH3 = N3.frac (77575084804796765966996044583766837783131127543917) (542751650908446913361752634917696874258332237987839) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542751650908446913361752634917696874258332237987839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2495841458291143126206733304452848218120930825286567412404745193545463432679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (77575084804796765966996044583766837783131127543917 : Int) * (2495841458291143126206733304452848218120930825286567412404745193545463432679 : Int) = (231371990866461546106355613680815236016034310191588245872871480624428197 : Int) * 4598496299575788220545561 * 542751650908446913361752634917696874258332237987839 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH3) = N3.frac (231371990866461546106355613680815236016034310191588245872871480624428197) (2495841458291143126206733304452848218120930825286567412404745193545463432679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2495841458291143126206733304452848218120930825286567412404745193545463432679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12479207291455715631033666522264241090604654126432837062023725967727317163395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2495841458291143126206733304452848218120930825286567412404745193545463432679 + (231371990866461546106355613680815236016034310191588245872871480624428197 : Int) * 5) * (12479207291455715631033666522264241090604654126432837062023725967727317163395 : Int) = (2496998318245475433937265082521252294301010996837525353634109550948585573664 : Int) * 5 * 2495841458291143126206733304452848218120930825286567412404745193545463432679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH3)) = N3.frac (2496998318245475433937265082521252294301010996837525353634109550948585573664) (12479207291455715631033666522264241090604654126432837062023725967727317163395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12479207291455715631033666522264241090604654126432837062023725967727317163395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12479207291455715631033666522264241090604654126432837062023725967727317163395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2496998318245475433937265082521252294301010996837525353634109550948585573664 : Int) * 12479207291455715631033666522264241090604654126432837062023725967727317163395 = (2496998318245475433937265082521252294301010996837525353634109550948585573664 : Int) * 12479207291455715631033666522264241090604654126432837062023725967727317163395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH3)) = q11EdgeS001G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 2 3 q11EdgeS001G039082F01LogH3 q11EdgeS001G039082F01LogH2 q11EdgeS001G039082F01LogH3_exact hBridge32
theorem q11EdgeS001G039082F01LogH1_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 1 5 = q11EdgeS001G039082F01LogH1 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH1 = N3.frac (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289) (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH2 = N3.frac (2496998318245475433937265082521252294301010996837525353634109550948585573664) (12479207291455715631033666522264241090604654126432837062023725967727317163395) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12479207291455715631033666522264241090604654126432837062023725967727317163395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (2496998318245475433937265082521252294301010996837525353634109550948585573664 : Int) * (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) = (7447435907242970567746973387533475810956031138075824157861984610569332374691974741890997437499424 : Int) * 4598496299575788220545561 * 12479207291455715631033666522264241090604654126432837062023725967727317163395 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH2) = N3.frac (7447435907242970567746973387533475810956031138075824157861984610569332374691974741890997437499424) (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 + (7447435907242970567746973387533475810956031138075824157861984610569332374691974741890997437499424 : Int) * 3) * (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) = (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289 : Int) * 3 * 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH2)) = N3.frac (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289) (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289 : Int) * 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 = (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289 : Int) * 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH2)) = q11EdgeS001G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 1 4 q11EdgeS001G039082F01LogH2 q11EdgeS001G039082F01LogH1 q11EdgeS001G039082F01LogH2_exact hBridge32
theorem q11EdgeS001G039082F01LogH0_exact : hsum (q11EdgeS001G039082F01LogY ^ 2) 0 6 = q11EdgeS001G039082F01LogH0 := by
  have hBridge1 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt2 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge6 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge8 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F01LogH0 = N3.frac (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844) (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F01LogH1 = N3.frac (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289) (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595) := rfl
  have hInt19 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2982555435790576482841 : Int) * (19135976953040010707858160829449279154977523218251273643688502392659821735771792352298870692730479289 : Int) * (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) = (57074112080452677064441362279145539149355345546778934265949903394033954283936908202880938761464529166677001258057814380049 : Int) * 4598496299575788220545561 * 57385588551398303211871241568185237037499701561339593458591921224147757210191301132670939085878939595 := rfl
  have hBridge23 : ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH1) = N3.frac (57074112080452677064441362279145539149355345546778934265949903394033954283936908202880938761464529166677001258057814380049) (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 + (57074112080452677064441362279145539149355345546778934265949903394033954283936908202880938761464529166677001258057814380049 : Int) * 1) * (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) = (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844 : Int) * 1 * 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH1)) = N3.frac (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844) (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844 : Int) * 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 = (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844 : Int) * 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F01LogY ^ 2) * q11EdgeS001G039082F01LogH1)) = q11EdgeS001G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 0 5 q11EdgeS001G039082F01LogH1 q11EdgeS001G039082F01LogH0 q11EdgeS001G039082F01LogH1_exact hBridge32
theorem q11EdgeS001G039082F01LogP0_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F01LogP0 := by
  have hBridge1 : q11EdgeS001G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082F01LogP1_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F01LogP1 := by
  have hBridge1 : q11EdgeS001G039082F01LogP1 = N3.frac (2982555435790576482841) (4598496299575788220545561) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2982555435790576482841 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 1 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP0 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2982555435790576482841 : Int) * 4598496299575788220545561 = (2982555435790576482841 : Int) * 4598496299575788220545561 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP0 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 0 q11EdgeS001G039082F01LogP0 q11EdgeS001G039082F01LogP1 q11EdgeS001G039082F01LogP0_exact hBridge19
theorem q11EdgeS001G039082F01LogP2_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F01LogP2 := by
  have hBridge1 : q11EdgeS001G039082F01LogP2 = N3.frac (8895636927563915596986228756891245967431281) (21146168217212217403704648113676501594480476804721) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP1 = N3.frac (2982555435790576482841) (4598496299575788220545561) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21146168217212217403704648113676501594480476804721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2982555435790576482841 : Int) * (2982555435790576482841 : Int) * (21146168217212217403704648113676501594480476804721 : Int) = (8895636927563915596986228756891245967431281 : Int) * 4598496299575788220545561 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP1 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (8895636927563915596986228756891245967431281) (21146168217212217403704648113676501594480476804721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21146168217212217403704648113676501594480476804721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21146168217212217403704648113676501594480476804721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8895636927563915596986228756891245967431281 : Int) * 21146168217212217403704648113676501594480476804721 = (8895636927563915596986228756891245967431281 : Int) * 21146168217212217403704648113676501594480476804721 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP1 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 1 q11EdgeS001G039082F01LogP1 q11EdgeS001G039082F01LogP2 q11EdgeS001G039082F01LogP1_exact hBridge19
theorem q11EdgeS001G039082F01LogP3_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F01LogP3 := by
  have hBridge1 : q11EdgeS001G039082F01LogP3 = N3.frac (26531730273125139128496546077910834914219733013636281568343149321) (97240576297057524397664933939721359147568733452723405678106955592680393481) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP2 = N3.frac (8895636927563915596986228756891245967431281) (21146168217212217403704648113676501594480476804721) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (21146168217212217403704648113676501594480476804721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97240576297057524397664933939721359147568733452723405678106955592680393481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8895636927563915596986228756891245967431281 : Int) * (2982555435790576482841 : Int) * (97240576297057524397664933939721359147568733452723405678106955592680393481 : Int) = (26531730273125139128496546077910834914219733013636281568343149321 : Int) * 21146168217212217403704648113676501594480476804721 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP2 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (26531730273125139128496546077910834914219733013636281568343149321) (97240576297057524397664933939721359147568733452723405678106955592680393481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97240576297057524397664933939721359147568733452723405678106955592680393481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97240576297057524397664933939721359147568733452723405678106955592680393481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26531730273125139128496546077910834914219733013636281568343149321 : Int) * 97240576297057524397664933939721359147568733452723405678106955592680393481 = (26531730273125139128496546077910834914219733013636281568343149321 : Int) * 97240576297057524397664933939721359147568733452723405678106955592680393481 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP2 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 2 q11EdgeS001G039082F01LogP2 q11EdgeS001G039082F01LogP3 q11EdgeS001G039082F01LogP2_exact hBridge19
theorem q11EdgeS001G039082F01LogP4_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F01LogP4 := by
  have hBridge1 : q11EdgeS001G039082F01LogP4 = N3.frac (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961) (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP3 = N3.frac (26531730273125139128496546077910834914219733013636281568343149321) (97240576297057524397664933939721359147568733452723405678106955592680393481) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (97240576297057524397664933939721359147568733452723405678106955592680393481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26531730273125139128496546077910834914219733013636281568343149321 : Int) * (2982555435790576482841 : Int) * (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 : Int) = (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961 : Int) * 97240576297057524397664933939721359147568733452723405678106955592680393481 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP3 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961) (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961 : Int) * 447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 = (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961 : Int) * 447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP3 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 3 q11EdgeS001G039082F01LogP3 q11EdgeS001G039082F01LogP4 q11EdgeS001G039082F01LogP3_exact hBridge19
theorem q11EdgeS001G039082F01LogP5_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F01LogP5 := by
  have hBridge1 : q11EdgeS001G039082F01LogP5 = N3.frac (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201) (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP4 = N3.frac (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961) (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79132356347038780145841893681066481473285064511759441168610808926695391992973457300961 : Int) * (2982555435790576482841 : Int) * (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 : Int) = (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201 : Int) * 447160430270636128923672012219625223668828843335113715261755230318034471767724424410422901967887841 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP4 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201) (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201 : Int) * 2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 = (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201 : Int) * 2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP4 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 4 q11EdgeS001G039082F01LogP4 q11EdgeS001G039082F01LogP5 q11EdgeS001G039082F01LogP4_exact hBridge19
theorem q11EdgeS001G039082F01LogP6_exact : (q11EdgeS001G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F01LogP6 := by
  have hBridge1 : q11EdgeS001G039082F01LogP6 = N3.frac (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041) (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361) := rfl
  have hBridge2 : q11EdgeS001G039082F01LogP5 = N3.frac (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201) (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801) := rfl
  have hBridge3 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hInt4 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge8 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge10 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge9.trans hBridge8
  have hInt11 : (2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236016639569777439839513434262287736251721777980918536873885485447817850149341196078488410531496640189310201 : Int) * (2982555435790576482841 : Int) * (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 : Int) = (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041 : Int) * 2056265583916237515675109588121359507119640321002899022213895165068274963130730300908550475958045510562699824949535878423801 * 4598496299575788220545561 := rfl
  have hBridge15 : (q11EdgeS001G039082F01LogP5 * (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041) (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041 : Int) * 9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 = (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041 : Int) * 9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 := rfl
  have hBridge19 : (q11EdgeS001G039082F01LogP5 * (q11EdgeS001G039082F01LogY ^ 2)) = q11EdgeS001G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01LogY ^ 2) 5 q11EdgeS001G039082F01LogP5 q11EdgeS001G039082F01LogP6 q11EdgeS001G039082F01LogP5_exact hBridge19
def q11EdgeS001G039082F01LogPositive : QI := ⟨((2992477798353 : Rat) / 1099511627776), ((2992477798355 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082F01LogPositive_exact : logPos q11EdgeS001G039082F01LogArgument q11EdgeS001G039082F01LogK = q11EdgeS001G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082F01LogArgument q11EdgeS001G039082F01LogK q11EdgeS001G039082F01LogDown q11EdgeS001G039082F01LogUp q11EdgeS001G039082F01LogY q11EdgeS001G039082F01LogH0 q11EdgeS001G039082F01LogP6 q11EdgeS001G039082F01LogPositive
    q11EdgeS001G039082F01LogDown_exact q11EdgeS001G039082F01LogUp_exact q11EdgeS001G039082F01LogY_exact q11EdgeS001G039082F01LogH0_exact q11EdgeS001G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01LogDown = N3.frac (1044898850555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082F01LogUp = N3.frac (261224712639) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082F01LogY = N3.frac (-54612777221) (2144410478331) := rfl
  have hBridge7 : q11EdgeS001G039082F01LogH0 = N3.frac (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844) (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795) := rfl
  have hBridge8 : q11EdgeS001G039082F01LogP6 = N3.frac (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041) (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044898850555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044898850554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144410478331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144410478330 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54612777221 : Int) * 1 < (0 : Int) * 2144410478331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54612777220 rfl
  have hBridge16 : q11EdgeS001G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082F01LogY) = N3.frac (54612777221) (2144410478331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54612777221) (2144410478331))
  have hInt18 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54612777221 : Int) * (263944490714664267188703505171186948952836529874252153451715829420489320889394325524800192020043971718046487869781828878767844 : Int) * (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) = (-14414741670110262701785884495735854311303960642053244000438062772340420814542073881507466797328683394061697467353873878430092481350481524 : Int) * 2144410478331 * 263887416602583814511639063808907803413687174528705374517449879517095286935110388616597311081282507188879810868523771064387795 := rfl
  have hBridge22 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0) = N3.frac (-14414741670110262701785884495735854311303960642053244000438062772340420814542073881507466797328683394061697467353873878430092481350481524) (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14414741670110262701785884495735854311303960642053244000438062772340420814542073881507466797328683394061697467353873878430092481350481524 : Int) * (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) = (-28829483340220525403571768991471708622607921284106488000876125544680841629084147763014933594657366788123394934707747756860184962700963048 : Int) * 1 * 565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) = N3.frac (-28829483340220525403571768991471708622607921284106488000876125544680841629084147763014933594657366788123394934707747756860184962700963048) (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20276965803020660210996287297807314884289776334876743167167222780408744740824152247737785425808389053215021909691914988685686534042702071933797210750308943984491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54612777221 : Int) * (703932711285864969736752956903973505647267819037065964312092719482298692120068869842780444804226052258637686146165782112502761041 : Int) * (20276965803020660210996287297807314884289776334876743167167222780408744740824152247737785425808389053215021909691914988685686534042702071933797210750308943984491 : Int) = (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 2144410478331 * 9455729678583865643369155263870205959676689362932575163455501638947398250090327821536547685568523774622146077898423996089664784475569526792987297361 := rfl
  have hBridge32 : ((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) = N3.frac (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061) (20276965803020660210996287297807314884289776334876743167167222780408744740824152247737785425808389053215021909691914988685686534042702071933797210750308943984491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144410478331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54612777221 : Int) * (-54612777221 : Int) * (4598496299575788220545561 : Int) = (2982555435790576482841 : Int) * 2144410478331 * 2144410478331 := rfl
  have hBridge37 : (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) = N3.frac (2982555435790576482841) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082F01LogY ^ 2) = (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogY) := pow_two q11EdgeS001G039082F01LogY
  have hBridge39 : (q11EdgeS001G039082F01LogY ^ 2) = N3.frac (2982555435790576482841) (4598496299575788220545561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4598496299575788220545561 - (2982555435790576482841 : Int) * 1) * (4598496299575788220545561 : Int) = (4595513744139997644062720 : Int) * 1 * 4598496299575788220545561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2)) = N3.frac (4595513744139997644062720) (4598496299575788220545561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20276965803020660210996287297807314884289776334876743167167222780408744740824152247737785425808389053215021909691914988685686534042702071933797210750308943984491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4598496299575788220545561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20263814292040273442453635867404267859606244507701487367590150063659953317390435570804788528856270097862963205129986564701607493854753002074222008508971556536320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4595513744139997644062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 4598496299575788220545561 * (20263814292040273442453635867404267859606244507701487367590150063659953317390435570804788528856270097862963205129986564701607493854753002074222008508971556536320 : Int) = (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 20276965803020660210996287297807314884289776334876743167167222780408744740824152247737785425808389053215021909691914988685686534042702071933797210750308943984491 * (4595513744139997644062720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))) = N3.frac (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061) (20263814292040273442453635867404267859606244507701487367590150063659953317390435570804788528856270097862963205129986564701607493854753002074222008508971556536320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20263814292040273442453635867404267859606244507701487367590150063659953317390435570804788528856270097862963205129986564701607493854753002074222008508971556536320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * (10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 : Int) = (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 1 * 20263814292040273442453635867404267859606244507701487367590150063659953317390435570804788528856270097862963205129986564701607493854753002074222008508971556536320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2)))) = N3.frac (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061) (10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G039082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G039082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261224712639 : Int) * 1099511627776 - (1044898850555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044898850555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044898850555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044898850555 : Int) = (1 : Int) * 1099511627776 * (1044898850555 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) / q11EdgeS001G039082F01LogDown) = N3.frac (1) (1044898850555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28829483340220525403571768991471708622607921284106488000876125544680841629084147763014933594657366788123394934707747756860184962700963048 : Int) * 10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 - (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145) * (22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952 : Int) = (-1135596745083758676343360644314425522936646586341563044965804091066121105517824737922984504805538629476196313311742693776011636937796179960736192813983510998139 : Int) * 565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 * 10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) = N3.frac (-1135596745083758676343360644314425522936646586341563044965804091066121105517824737922984504805538629476196313311742693776011636937796179960736192813983510998139) (22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1135596745083758676343360644314425522936646586341563044965804091066121105517824737922984504805538629476196313311742693776011636937796179960736192813983510998139 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952) * (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Int) = (28927778495862777809875454528120643219369846763247841836528112950791321356069068940043536531369694075762625929517515567760430430842691828839663232155690382317886575098152145993 : Int) * 22290195721244300786698999454144694645566868958471636104349165070025948649129479127885267381741897107649259525642985221171768243240228302281644209359868712189952 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogK : Rat) * L2.lo)) = N3.frac (28927778495862777809875454528120643219369846763247841836528112950791321356069068940043536531369694075762625929517515567760430430842691828839663232155690382317886575098152145993) (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28829483340220525403571768991471708622607921284106488000876125544680841629084147763014933594657366788123394934707747756860184962700963048 : Int) * 10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 + (38443720340029456038521196251309718953600622808393826250457856205382824925732989371901013727308484351325283826455469901843340047479531047061 : Int) * 565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145) * (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) = (-5677983725418793380871041374091479581835766614179001407849806753545941350079050853096500375661567381199159264557926813150901940506960561963127483025367871955353 : Int) * 565882941262278628607422503989285013497023428603500971659135194441572623548225763411604737221421428061848701388639872460027768475628370145 * 10131907146020136721226817933702133929803122253850743683795075031829976658695217785402394264428135048931481602564993282350803746927376501037111004254485778268160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) = N3.frac (-5677983725418793380871041374091479581835766614179001407849806753545941350079050853096500375661567381199159264557926813150901940506960561963127483025367871955353) (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044898850555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5677983725418793380871041374091479581835766614179001407849806753545941350079050853096500375661567381199159264557926813150901940506960561963127483025367871955353 : Int) * 1044898850555 + (1 : Int) * 111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760) * (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) = (-5677983725312131402491962761905136025703703879518570374687296375515998484754324490357729762296064446163049925751394855927875338604700762212704796035212193472921 : Int) * 111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 * 1044898850555 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) / q11EdgeS001G039082F01LogDown)) = N3.frac (-5677983725312131402491962761905136025703703879518570374687296375515998484754324490357729762296064446163049925751394855927875338604700762212704796035212193472921) (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5677983725312131402491962761905136025703703879518570374687296375515998484754324490357729762296064446163049925751394855927875338604700762212704796035212193472921 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760) * (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Int) = (28927778495872949888930348438918895096650416702028830409893616401088108595613153727475035224331789172710833497537588176241376784430523310965366236315571013532353326596107217847 : Int) * 111450978606221503933494997270723473227834344792358180521745825350129743245647395639426336908709485538246297628214926105858841216201141511408221046799343560949760 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) / q11EdgeS001G039082F01LogDown)) + ((q11EdgeS001G039082F01LogK : Rat) * L2.hi)) = N3.frac (28927778495872949888930348438918895096650416702028830409893616401088108595613153727475035224331789172710833497537588176241376784430523310965366236315571013532353326596107217847) (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992477798353 : Int) * 10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 ≤ (28927778495862777809875454528120643219369846763247841836528112950791321356069068940043536531369694075762625929517515567760430430842691828839663232155690382317886575098152145993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384720684648929218151554210757367266941042055289507073468158814441267859962429978158762795932036644916249463422706277011935885594331194546965950661639138306933010471025901568 rfl
  have hInt115 : (28927778495862777809875454528120643219369846763247841836528112950791321356069068940043536531369694075762625929517515567760430430842691828839663232155690382317886575098152145993 : Int) * 1099511627776 < ((2992477798353 : Int)+1) * 10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10244072898860659398552909487698774512752022137707298167329439580918700634991430842556792100299565598339966359580578759633842886397507404792349563597636637693066989528974098431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogK : Rat) * L2.lo))) = N3.frac (2992477798353) 1099511627776 := root129_rdn_cert (2992477798353 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992477798355 : Int)-1) * 10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 < (28927778495872949888930348438918895096650416702028830409893616401088108595613153727475035224331789172710833497537588176241376784430523310965366236315571013532353326596107217847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940246300651900122223555636308471133345393325853399074235408473343600105974643151412823012532667480932308833015089154654407811612851347371302616875057061654400399977608118271 rfl
  have hInt119 : (28927778495872949888930348438918895096650416702028830409893616401088108595613153727475035224331789172710833497537588176241376784430523310965366236315571013532353326596107217847 : Int) * 1099511627776 ≤ (2992477798355 : Int) * 10628793583509588616704463698456141779693064192996805240797598395359968494953860820715554896231602243256215823003285036645778771991838599339315514259275776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9688547282857688494480908062147670646347670867143406166562189922016368388979217669302731883698934762323906989988195881991370960378987251968012897384218714345599600022391881728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) / q11EdgeS001G039082F01LogDown)) + ((q11EdgeS001G039082F01LogK : Rat) * L2.hi))) = N3.frac (2992477798355) 1099511627776 := root129_rup_cert (2992477798355 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082F01LogPositive.lo = N3.frac (2992477798353) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082F01LogPositive.hi = N3.frac (2992477798355) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992477798353 : Int) * 1099511627776 = (2992477798353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogK : Rat) * L2.lo))) = q11EdgeS001G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992477798355 : Int) * 1099511627776 = (2992477798355 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082F01LogY * q11EdgeS001G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082F01LogY) * q11EdgeS001G039082F01LogP6) / ((1 : Rat) - (q11EdgeS001G039082F01LogY ^ 2))))) + ((q11EdgeS001G039082F01LogUp - q11EdgeS001G039082F01LogDown) / q11EdgeS001G039082F01LogDown)) + ((q11EdgeS001G039082F01LogK : Rat) * L2.hi))) = q11EdgeS001G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082F01LogValue : QI := ⟨((2992477798353 : Rat) / 1099511627776), ((2992477798355 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082F01LogValue_exact : logI q11EdgeS001G039082F01LogArgument = q11EdgeS001G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082F01LogArgument q11EdgeS001G039082F01LogK q11EdgeS001G039082F01LogPositive q11EdgeS001G039082F01LogValue q11EdgeS001G039082F01LogK_exact q11EdgeS001G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01LogArgument = N3.frac (382970981889078882426338710404886556576529721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (382970981889078882426338710404886556576529721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382970981889078882426338710404886556576529720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F01LogPositive.lo = N3.frac (2992477798353) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082F01LogPositive.hi = N3.frac (2992477798355) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082F01LogValue.lo = N3.frac (2992477798353) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082F01LogValue.hi = N3.frac (2992477798355) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992477798353 : Int) * 1099511627776 = (2992477798353 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082F01LogPositive.lo = q11EdgeS001G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992477798355 : Int) * 1099511627776 = (2992477798355 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082F01LogPositive.hi = q11EdgeS001G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082F01AtanMagnitude : Rat := ((19557155384117154623189 : Rat) / 699038747550000000000)
def q11EdgeS001G039082F01AtanReduced : Rat := ((699038747550000000000 : Rat) / 19557155384117154623189)
def q11EdgeS001G039082F01AtanRatio : Rat := ((699038747550000000000 : Rat) / 19557155384117154623189)
def q11EdgeS001G039082F01AtanDown : Rat := ((19650128459 : Rat) / 549755813888)
def q11EdgeS001G039082F01AtanUp : Rat := ((39300256919 : Rat) / 1099511627776)
def q11EdgeS001G039082F01AtanIndex : Nat := 0
theorem q11EdgeS001G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082F01AtanArgument = q11EdgeS001G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082F01AtanArgument = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (19557155384117154623189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19557155384117154623189 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082F01AtanMagnitude = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19557155384117154623189 : Int) * 699038747550000000000 = (19557155384117154623189 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082F01AtanArgument = q11EdgeS001G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082F01AtanMagnitude = q11EdgeS001G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G039082F01AtanMagnitude = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (19557155384117154623189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18858116636567154623188 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (19557155384117154623189 : Int) = (699038747550000000000 : Int) * 1 * (19557155384117154623189 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082F01AtanMagnitude) = N3.frac (699038747550000000000) (19557155384117154623189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082F01AtanReduced = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hInt14 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 19557155384117154623189 = (699038747550000000000 : Int) * 19557155384117154623189 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082F01AtanMagnitude) = q11EdgeS001G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082F01AtanIndex_exact : atIdx q11EdgeS001G039082F01AtanReduced = q11EdgeS001G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G039082F01AtanReduced = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19557155384117154623189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19557155384117154623188 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (699038747550000000000 : Int) * 8 < (1 : Int) * 19557155384117154623189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13964845403717154623188 rfl
  have hBridge13 : q11EdgeS001G039082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082F01AtanIndex]
theorem q11EdgeS001G039082F01AtanRatio_exact : (q11EdgeS001G039082F01AtanReduced - (q11EdgeS001G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082F01AtanReduced * ((q11EdgeS001G039082F01AtanIndex : Rat) / 4)) = q11EdgeS001G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G039082F01AtanReduced = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 1 - (0 : Int) * 19557155384117154623189) * (19557155384117154623189 : Int) = (699038747550000000000 : Int) * 19557155384117154623189 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082F01AtanReduced - ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (699038747550000000000) (19557155384117154623189) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19557155384117154623189 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082F01AtanReduced * ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082F01AtanReduced * ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (699038747550000000000 : Int) * 1 * (19557155384117154623189 : Int) = (699038747550000000000 : Int) * 19557155384117154623189 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F01AtanReduced - ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F01AtanReduced * ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (699038747550000000000) (19557155384117154623189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082F01AtanRatio = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hInt35 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19557155384117154623189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (699038747550000000000 : Int) * 19557155384117154623189 = (699038747550000000000 : Int) * 19557155384117154623189 := rfl
  have hBridge38 : ((q11EdgeS001G039082F01AtanReduced - ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F01AtanReduced * ((q11EdgeS001G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082F01AtanDown_exact : rdn q11EdgeS001G039082F01AtanRatio = q11EdgeS001G039082F01AtanDown := by
  have hBridge1 : q11EdgeS001G039082F01AtanRatio = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hInt2 : 0 < (19557155384117154623189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39300256918 : Int) * 19557155384117154623189 ≤ (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16145678646340819528498 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 < ((39300256918 : Int)+1) * 19557155384117154623189 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411476737776335094690 rfl
  have hBridge5 : (rdn q11EdgeS001G039082F01AtanRatio) = N3.frac (39300256918) 1099511627776 := root129_rdn_cert (39300256918 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39300256918 : Int) * 549755813888 = (19650128459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082F01AtanRatio) = q11EdgeS001G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082F01AtanUp_exact : rup q11EdgeS001G039082F01AtanRatio = q11EdgeS001G039082F01AtanUp := by
  have hBridge1 : q11EdgeS001G039082F01AtanRatio = N3.frac (699038747550000000000) (19557155384117154623189) := rfl
  have hInt2 : 0 < (19557155384117154623189 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39300256919 : Int)-1) * 19557155384117154623189 < (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16145678646340819528497 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 ≤ (39300256919 : Int) * 19557155384117154623189 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3411476737776335094691 rfl
  have hBridge5 : (rup q11EdgeS001G039082F01AtanRatio) = N3.frac (39300256919) 1099511627776 := root129_rup_cert (39300256919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F01AtanUp = N3.frac (39300256919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39300256919 : Int) * 1099511627776 = (39300256919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082F01AtanRatio) = q11EdgeS001G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082F01AtanH0 : Rat := ((8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G039082F01AtanH1 : Rat := ((9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G039082F01AtanH2 : Rat := ((19114199366675407953393972078360204473209856425287851145631056898427925517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G039082F01AtanH3 : Rat := ((9034064882349837546553870304661350584871490340879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G039082F01AtanH4 : Rat := ((3321070856004133415009855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F01AtanP1 : Rat := ((386127548455201714681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G039082F01AtanP2 : Rat := ((149094483676024148077548865424522530931761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G039082F01AtanP3 : Rat := ((57569487470017295304777413550215357240243801317883467802883241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G039082F01AtanP4 : Rat := ((22229165062620231163283832779387239902217660237651458390846295271237975018838561121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G039082F01AtanP5 : Rat := ((8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G039082F01AtanP6 : Rat := ((3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G039082F01AtanH6_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 6 0 = q11EdgeS001G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082F01AtanH5_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 5 1 = q11EdgeS001G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-386127548455201714681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH6)) = q11EdgeS001G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 5 0 q11EdgeS001G039082F01AtanH6 q11EdgeS001G039082F01AtanH5 q11EdgeS001G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_54d056bf60841d32 : q11EdgeS001G039082F01AtanH4 = N3.frac (3321070856004133415009855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanH4_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 4 2 = q11EdgeS001G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH4 = N3.frac (3321070856004133415009855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54d056bf60841d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-386127548455201714681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-386127548455201714681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH5) = N3.frac (-386127548455201714681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-386127548455201714681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321070856004133415009855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH5)) = N3.frac (3321070856004133415009855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321070856004133415009855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321070856004133415009855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH5)) = q11EdgeS001G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 4 1 q11EdgeS001G039082F01AtanH5 q11EdgeS001G039082F01AtanH4 q11EdgeS001G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ca8e5cc5ebee1c6 : q11EdgeS001G039082F01AtanH3 = N3.frac (9034064882349837546553870304661350584871490340879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanH3_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 3 3 = q11EdgeS001G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH3 = N3.frac (9034064882349837546553870304661350584871490340879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ca8e5cc5ebee1c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH4 = N3.frac (3321070856004133415009855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54d056bf60841d32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-386127548455201714681 : Int) * (3321070856004133415009855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1282356947874894261632799681521514178513181255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH4) = N3.frac (-1282356947874894261632799681521514178513181255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1282356947874894261632799681521514178513181255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034064882349837546553870304661350584871490340879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH4)) = N3.frac (9034064882349837546553870304661350584871490340879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034064882349837546553870304661350584871490340879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034064882349837546553870304661350584871490340879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH4)) = q11EdgeS001G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 3 2 q11EdgeS001G039082F01AtanH4 q11EdgeS001G039082F01AtanH3 q11EdgeS001G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_23a1a72f2c38cc4b : q11EdgeS001G039082F01AtanH2 = N3.frac (19114199366675407953393972078360204473209856425287851145631056898427925517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanH2_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 2 4 = q11EdgeS001G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH2 = N3.frac (19114199366675407953393972078360204473209856425287851145631056898427925517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23a1a72f2c38cc4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH3 = N3.frac (9034064882349837546553870304661350584871490340879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ca8e5cc5ebee1c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-386127548455201714681 : Int) * (9034064882349837546553870304661350584871490340879 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3488301325606973075034234374342016196923529113692077055892049988744599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH3) = N3.frac (-3488301325606973075034234374342016196923529113692077055892049988744599) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3488301325606973075034234374342016196923529113692077055892049988744599 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19114199366675407953393972078360204473209856425287851145631056898427925517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH3)) = N3.frac (19114199366675407953393972078360204473209856425287851145631056898427925517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19114199366675407953393972078360204473209856425287851145631056898427925517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19114199366675407953393972078360204473209856425287851145631056898427925517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH3)) = q11EdgeS001G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 2 3 q11EdgeS001G039082F01AtanH3 q11EdgeS001G039082F01AtanH2 q11EdgeS001G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5199d5c800b14869 : q11EdgeS001G039082F01AtanH1 = N3.frac (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanH1_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 1 5 = q11EdgeS001G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH1 = N3.frac (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5199d5c800b14869
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH2 = N3.frac (19114199366675407953393972078360204473209856425287851145631056898427925517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23a1a72f2c38cc4b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-386127548455201714681 : Int) * (19114199366675407953393972078360204473209856425287851145631056898427925517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7380518942138344511408842667337810637618155921887336129792365923327607276576507664632153415077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH2) = N3.frac (-7380518942138344511408842667337810637618155921887336129792365923327607276576507664632153415077) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7380518942138344511408842667337810637618155921887336129792365923327607276576507664632153415077 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH2)) = N3.frac (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH2)) = q11EdgeS001G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 1 4 q11EdgeS001G039082F01AtanH2 q11EdgeS001G039082F01AtanH1 q11EdgeS001G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9f9aaa5dfcae30a0 : q11EdgeS001G039082F01AtanH0 = N3.frac (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanH0_exact : hsum (-q11EdgeS001G039082F01AtanDown ^ 2) 0 6 = q11EdgeS001G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge8 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (-386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F01AtanH0 = N3.frac (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f9aaa5dfcae30a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F01AtanH1 = N3.frac (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5199d5c800b14869
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-386127548455201714681 : Int) * (9629592240779155191294255495714821143917552638304417153279711763118327796147797848884278824755803 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3718250844555287703207446275565636060834133946885919307614281349868870343167701537293262525665566954933985036705043843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH1) = N3.frac (-3718250844555287703207446275565636060834133946885919307614281349868870343167701537293262525665566954933985036705043843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3718250844555287703207446275565636060834133946885919307614281349868870343167701537293262525665566954933985036705043843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH1)) = N3.frac (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F01AtanDown ^ 2)) * q11EdgeS001G039082F01AtanH1)) = q11EdgeS001G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F01AtanDown ^ 2) 0 5 q11EdgeS001G039082F01AtanH1 q11EdgeS001G039082F01AtanH0 q11EdgeS001G039082F01AtanH1_exact hBridge33
theorem q11EdgeS001G039082F01AtanP0_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee0439fe349c4d6a : q11EdgeS001G039082F01AtanP1 = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP1_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP1 = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee0439fe349c4d6a
  have hBridge2 : q11EdgeS001G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP0 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386127548455201714681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (386127548455201714681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP0 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 0 q11EdgeS001G039082F01AtanP0 q11EdgeS001G039082F01AtanP1 q11EdgeS001G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc385c00d8de0c0f : q11EdgeS001G039082F01AtanP2 = N3.frac (149094483676024148077548865424522530931761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP2_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP2 = N3.frac (149094483676024148077548865424522530931761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc385c00d8de0c0f
  have hBridge2 : q11EdgeS001G039082F01AtanP1 = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ee0439fe349c4d6a
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386127548455201714681 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (149094483676024148077548865424522530931761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP1 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (149094483676024148077548865424522530931761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149094483676024148077548865424522530931761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (149094483676024148077548865424522530931761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP1 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 1 q11EdgeS001G039082F01AtanP1 q11EdgeS001G039082F01AtanP2 q11EdgeS001G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf38f1e901afb072 : q11EdgeS001G039082F01AtanP3 = N3.frac (57569487470017295304777413550215357240243801317883467802883241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP3_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP3 = N3.frac (57569487470017295304777413550215357240243801317883467802883241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf38f1e901afb072
  have hBridge2 : q11EdgeS001G039082F01AtanP2 = N3.frac (149094483676024148077548865424522530931761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc385c00d8de0c0f
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149094483676024148077548865424522530931761 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57569487470017295304777413550215357240243801317883467802883241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP2 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (57569487470017295304777413550215357240243801317883467802883241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57569487470017295304777413550215357240243801317883467802883241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57569487470017295304777413550215357240243801317883467802883241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP2 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 2 q11EdgeS001G039082F01AtanP2 q11EdgeS001G039082F01AtanP3 q11EdgeS001G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27cd002c9c017e73 : q11EdgeS001G039082F01AtanP4 = N3.frac (22229165062620231163283832779387239902217660237651458390846295271237975018838561121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP4_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP4 = N3.frac (22229165062620231163283832779387239902217660237651458390846295271237975018838561121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27cd002c9c017e73
  have hBridge2 : q11EdgeS001G039082F01AtanP3 = N3.frac (57569487470017295304777413550215357240243801317883467802883241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf38f1e901afb072
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57569487470017295304777413550215357240243801317883467802883241 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (22229165062620231163283832779387239902217660237651458390846295271237975018838561121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP3 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (22229165062620231163283832779387239902217660237651458390846295271237975018838561121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22229165062620231163283832779387239902217660237651458390846295271237975018838561121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (22229165062620231163283832779387239902217660237651458390846295271237975018838561121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP3 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 3 q11EdgeS001G039082F01AtanP3 q11EdgeS001G039082F01AtanP4 q11EdgeS001G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2e59228cac09499 : q11EdgeS001G039082F01AtanP5 = N3.frac (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP5_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP5 = N3.frac (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2e59228cac09499
  have hBridge2 : q11EdgeS001G039082F01AtanP4 = N3.frac (22229165062620231163283832779387239902217660237651458390846295271237975018838561121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27cd002c9c017e73
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22229165062620231163283832779387239902217660237651458390846295271237975018838561121 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP4 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP4 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 4 q11EdgeS001G039082F01AtanP4 q11EdgeS001G039082F01AtanP5 q11EdgeS001G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab9ec47beaf7c34a : q11EdgeS001G039082F01AtanP6 = N3.frac (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanP6_exact : (q11EdgeS001G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G039082F01AtanP6 = N3.frac (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab9ec47beaf7c34a
  have hBridge2 : q11EdgeS001G039082F01AtanP5 = N3.frac (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2e59228cac09499
  have hBridge3 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19650128459 : Int) * (19650128459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (386127548455201714681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F01AtanDown ^ 2) = (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanDown) := pow_two q11EdgeS001G039082F01AtanDown
  have hBridge10 : (q11EdgeS001G039082F01AtanDown ^ 2) = N3.frac (386127548455201714681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8583293009835570366703681943394211857793810505842836621740323453920672900693335623677417607402021517401 : Int) * (386127548455201714681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F01AtanP5 * (q11EdgeS001G039082F01AtanDown ^ 2)) = N3.frac (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F01AtanP5 * (q11EdgeS001G039082F01AtanDown ^ 2)) = q11EdgeS001G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F01AtanDown ^ 2) 5 q11EdgeS001G039082F01AtanP5 q11EdgeS001G039082F01AtanP6 q11EdgeS001G039082F01AtanP5_exact hBridge19
def q11EdgeS001G039082F01AtanSeries : QI := ⟨((51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Rat) / (3465 * 2 ^ 507)), ((51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G039082F01AtanShifted : QI := ⟨((51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Rat) / (3465 * 2 ^ 507)), ((51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G039082F01AtanPositive : QI := ⟨((42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Rat) / (66089630126953125 * 2 ^ 507)), ((42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G039082F01AtanValue : QI := ⟨((1687825292965 : Rat) / 1099511627776), ((1687825292967 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27442e97437322e9 : q11EdgeS001G039082F01AtanSeries.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5eea99b6eb840b46 : q11EdgeS001G039082F01AtanSeries.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanSeries_exact : atser q11EdgeS001G039082F01AtanRatio = q11EdgeS001G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082F01AtanRatio q11EdgeS001G039082F01AtanDown q11EdgeS001G039082F01AtanUp q11EdgeS001G039082F01AtanH0 q11EdgeS001G039082F01AtanP6 q11EdgeS001G039082F01AtanSeries
    q11EdgeS001G039082F01AtanDown_exact q11EdgeS001G039082F01AtanUp_exact q11EdgeS001G039082F01AtanH0_exact q11EdgeS001G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01AtanDown = N3.frac (19650128459) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082F01AtanUp = N3.frac (39300256919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F01AtanH0 = N3.frac (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9f9aaa5dfcae30a0
  have hBridge7 : q11EdgeS001G039082F01AtanP6 = N3.frac (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab9ec47beaf7c34a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19650128459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19650128459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19650128459 : Int) * (8734070643267884422411792486332282161353648846671531533776599263975662389704053723649934422157613325550343838093734472317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (171625610110194692449556740952880346229233365165472789216979472945286617007299574662758497742323037791914443290160980064065629369503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) = N3.frac (171625610110194692449556740952880346229233365165472789216979472945286617007299574662758497742323037791914443290160980064065629369503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19650128459 : Int) * (3314245887560478364563346580163829792511552358996059254125645787306417052199015780860548413365550256464788135174592678664081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (65125357435275869995159993743157596688263320095777048618344665446903286670738768527277969887821695064753482066399802528750100159181179 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) = N3.frac (65125357435275869995159993743157596688263320095777048618344665446903286670738768527277969887821695064753482066399802528750100159181179) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (65125357435275869995159993743157596688263320095777048618344665446903286670738768527277969887821695064753482066399802528750100159181179 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5009642879636605384243076441781353591404870776598234509103435803607945128518366809790613068293976543442575543569215579134623089167783 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat)) = N3.frac (5009642879636605384243076441781353591404870776598234509103435803607945128518366809790613068293976543442575543569215579134623089167783) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((171625610110194692449556740952880346229233365165472789216979472945286617007299574662758497742323037791914443290160980064065629369503 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (5009642879636605384243076441781353591404870776598234509103435803607945128518366809790613068293976543442575543569215579134623089167783 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) - ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat))) = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((171625610110194692449556740952880346229233365165472789216979472945286617007299574662758497742323037791914443290160980064065629369503 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (5009642879636605384243076441781353591404870776598234509103435803607945128518366809790613068293976543442575543569215579134623089167783 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (51870657842331976497235012299956751773261887107683443066723200408805402145217286101648674190220365468687258879984826012937942474456510235913063895506405727 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) + ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat))) = N3.frac (51870657842331976497235012299956751773261887107683443066723200408805402145217286101648674190220365468687258879984826012937942474456510235913063895506405727) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39300256919 : Int) * 549755813888 - (19650128459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G039082F01AtanUp - q11EdgeS001G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((51870657842331976497235012299956751773261887107683443066723200408805402145217286101648674190220365468687258879984826012937942474456510235913063895506405727 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) + ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F01AtanUp - q11EdgeS001G039082F01AtanDown)) = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082F01AtanSeries.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27442e97437322e9
  have hBridge52 : q11EdgeS001G039082F01AtanSeries.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5eea99b6eb840b46
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) - ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat))) = q11EdgeS001G039082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanH0) + ((q11EdgeS001G039082F01AtanDown * q11EdgeS001G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F01AtanUp - q11EdgeS001G039082F01AtanDown)) = q11EdgeS001G039082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_207d2c7520328cb5 : q11EdgeS001G039082F01AtanShifted.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfb5c5e10495ba38 : q11EdgeS001G039082F01AtanShifted.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanShifted_exact : atanS q11EdgeS001G039082F01AtanReduced = q11EdgeS001G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082F01AtanReduced q11EdgeS001G039082F01AtanRatio q11EdgeS001G039082F01AtanIndex q11EdgeS001G039082F01AtanSeries q11EdgeS001G039082F01AtanShifted
    q11EdgeS001G039082F01AtanIndex_exact q11EdgeS001G039082F01AtanRatio_exact q11EdgeS001G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01AtanSeries.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27442e97437322e9
  have hBridge5 : q11EdgeS001G039082F01AtanSeries.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5eea99b6eb840b46
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082F01AtanSeries.lo) = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082F01AtanSeries.hi) = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082F01AtanShifted.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207d2c7520328cb5
  have hBridge17 : q11EdgeS001G039082F01AtanShifted.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfb5c5e10495ba38
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082F01AtanSeries.lo) = q11EdgeS001G039082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082F01AtanSeries.hi) = q11EdgeS001G039082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_594f1fd3374d811d : q11EdgeS001G039082F01AtanPositive.lo = N3.frac (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7348774e35be861e : q11EdgeS001G039082F01AtanPositive.hi = N3.frac (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F01AtanPositive_exact : atanP q11EdgeS001G039082F01AtanMagnitude = q11EdgeS001G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082F01AtanMagnitude q11EdgeS001G039082F01AtanReduced q11EdgeS001G039082F01AtanShifted q11EdgeS001G039082F01AtanPositive
    q11EdgeS001G039082F01AtanReduced_exact q11EdgeS001G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01AtanMagnitude = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (19557155384117154623189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18858116636567154623188 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082F01AtanShifted.lo = N3.frac (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207d2c7520328cb5
  have hBridge24 : q11EdgeS001G039082F01AtanShifted.hi = N3.frac (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfb5c5e10495ba38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (51870657843652393822289322978879754019506189018012897725455393406574808744961171975063040385742443184399539114368224489053137048227595103555731608956881247 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F01AtanShifted.hi) = N3.frac (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (51870657842331976462518187144075076460457367366138662678287445926979636997130475982645614449588083476838310316707568566880893957521846272510125887573669537 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F01AtanShifted.lo) = N3.frac (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082F01AtanPositive.lo = N3.frac (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_594f1fd3374d811d
  have hBridge46 : q11EdgeS001G039082F01AtanPositive.hi = N3.frac (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7348774e35be861e
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F01AtanShifted.hi) = q11EdgeS001G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F01AtanShifted.lo) = q11EdgeS001G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082F01AtanValue_exact : atanI q11EdgeS001G039082F01AtanArgument = q11EdgeS001G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082F01AtanArgument q11EdgeS001G039082F01AtanMagnitude q11EdgeS001G039082F01AtanPositive q11EdgeS001G039082F01AtanValue
    q11EdgeS001G039082F01AtanMagnitude_exact q11EdgeS001G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01AtanArgument = N3.frac (19557155384117154623189) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (19557155384117154623189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19557155384117154623189 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F01AtanPositive.lo = N3.frac (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_594f1fd3374d811d
  have hBridge10 : q11EdgeS001G039082F01AtanPositive.hi = N3.frac (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7348774e35be861e
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1687825292965 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25583189857362589938316583996221045782089952913143667146648765678348391079833435752988345817613573685567682053229323022629500006637022382186991279000897364784712559624192 rfl
  have hInt13 : (42507815523091763644109342494293026883955872674499949416623396160207128442136211218706565399230376094679835875277101138903401615673209477607827285203475471339094744839517 : Int) * 1099511627776 < ((1687825292965 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2107968483360387550930736070936256616422412051551692949932300216312506392193413203726817439000825495408446756590002285102281716828536423793925098189502635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G039082F01AtanPositive.lo) = N3.frac (1687825292965) 1099511627776 := root129_rdn_cert (1687825292965 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1687825292967 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25583190737660935942448656491645919752720121710998858193325376755485512897607088799879480867183518050616368339540160137912623516252222080190243235497339016168480067026943 rfl
  have hInt17 : (42507815523116948606706811954720791047354425971992150629070058545783381803361126588318446888851755298485194162218678687523054352364246198732774755095965231883586729069219 : Int) * 1099511627776 ≤ (1687825292967 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2107967603062041546798663575511382645792243253696501903255689139175384574419760156835682389430881130359760470279165169819158207213336725790673141693060983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G039082F01AtanPositive.hi) = N3.frac (1687825292967) 1099511627776 := root129_rup_cert (1687825292967 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082F01AtanValue.lo = N3.frac (1687825292965) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082F01AtanValue.hi = N3.frac (1687825292967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687825292965 : Int) * 1099511627776 = (1687825292965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082F01AtanPositive.lo) = q11EdgeS001G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687825292967 : Int) * 1099511627776 = (1687825292967 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082F01AtanPositive.hi) = q11EdgeS001G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082F01 : EV := ⟨⟨((890551884623 : Rat) / 549755813888), ((1781103769251 : Rat) / 1099511627776)⟩, ⟨((2992477798353 : Rat) / 2199023255552), ((2992477798355 : Rat) / 2199023255552)⟩, ⟨((1687825292965 : Rat) / 1099511627776), ((1687825292967 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082F01AtU_exact : edge q11EdgeS001G039082F01U q11EdgeS001G039082Y = q11EdgeS001G039082F01 := by
  refine q11Edge082_exact q11EdgeS001G039082F01U q11EdgeS001G039082Y q11EdgeS001G039082F01LogArgument q11EdgeS001G039082F01AtanArgument q11EdgeS001G039082F01LogValue q11EdgeS001G039082F01AtanValue q11EdgeS001G039082F01
    q11EdgeS001G039082F01LogArgument_exact q11EdgeS001G039082F01AtanArgument_exact q11EdgeS001G039082F01LogValue_exact q11EdgeS001G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F01U = N3.frac (19557155384117154623189) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (19557155384117154623189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19557155384117154623189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082F01LogValue.lo = N3.frac (2992477798353) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082F01LogValue.hi = N3.frac (2992477798355) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992477798353 : Int) * (2199023255552 : Int) = (2992477798353 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) = N3.frac (2992477798353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992477798355 : Int) * (2199023255552 : Int) = (2992477798355 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) = N3.frac (2992477798355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082F01AtanValue.lo = N3.frac (1687825292965) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082F01AtanValue.hi = N3.frac (1687825292967) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992477798353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793454542801 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (793454542801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19557155384117154623189 : Int) * (793454542801 : Int) * (11036098108161516100797186703360000 : Int) = (15517713783792792458563451427612389 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (15517713783792792458563451427612389) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1687825292965 : Int) * (8621951647001184453747802112 : Int) = (1843523873246039728102734375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.lo) = N3.frac (1843523873246039728102734375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15517713783792792458563451427612389 : Int) * 8621951647001184453747802112 + (1843523873246039728102734375 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (17877424341547723310534951427612389 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.lo)) = N3.frac (17877424341547723310534951427612389) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992477798355 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793454542803 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (793454542803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19557155384117154623189 : Int) * (793454542803 : Int) * (11036098108161516100797186703360000 : Int) = (15517713783831906769331685736858767 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (15517713783831906769331685736858767) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1687825292967 : Int) * (8621951647001184453747802112 : Int) = (1843523873248224224188828125 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.hi) = N3.frac (1843523873248224224188828125) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15517713783831906769331685736858767 : Int) * 8621951647001184453747802112 + (1843523873248224224188828125 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (17877424341589633776293385736858767 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.hi)) = N3.frac (17877424341589633776293385736858767) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1781103769246 : Int) * 11036098108161516100797186703360000 ≤ (17877424341547723310534951427612389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2296121861357870767903969707556864 rfl
  have hInt80 : (17877424341547723310534951427612389 : Int) * 1099511627776 < ((1781103769246 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8739976246803645332893216995803135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.lo))) = N3.frac (1781103769246) 1099511627776 := root129_rdn_cert (1781103769246 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1781103769251 : Int)-1) * 11036098108161516100797186703360000 < (17877424341589633776293385736858767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4232773855618224125366465506312191 rfl
  have hInt84 : (17877424341589633776293385736858767 : Int) * 1099511627776 ≤ (1781103769251 : Int) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6803324252543291975430721197047808 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.hi))) = N3.frac (1781103769251) 1099511627776 := root129_rup_cert (1781103769251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082F01.g.lo = N3.frac (890551884623) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1781103769246 : Int) * 549755813888 = (890551884623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.lo))) = q11EdgeS001G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082F01.g.hi = N3.frac (1781103769251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1781103769251 : Int) * 1099511627776 = (1781103769251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F01AtanValue.hi))) = q11EdgeS001G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082F01.l.lo = N3.frac (2992477798353) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992477798353 : Int) * 2199023255552 = (2992477798353 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.lo) = q11EdgeS001G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082F01.l.hi = N3.frac (2992477798355) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992477798355 : Int) * 2199023255552 = (2992477798355 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F01LogValue.hi) = q11EdgeS001G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082F01.a.lo = N3.frac (1687825292965) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687825292965 : Int) * 1099511627776 = (1687825292965 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082F01AtanValue.lo = q11EdgeS001G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082F01.a.hi = N3.frac (1687825292967) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687825292967 : Int) * 1099511627776 = (1687825292967 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082F01AtanValue.hi = q11EdgeS001G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082F01_exact : edge (q11EdgeS001G039082X + frequencyEdge 1) q11EdgeS001G039082Y = q11EdgeS001G039082F01 := by
  rw [q11EdgeS001G039082F01U_exact]
  exact q11EdgeS001G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
