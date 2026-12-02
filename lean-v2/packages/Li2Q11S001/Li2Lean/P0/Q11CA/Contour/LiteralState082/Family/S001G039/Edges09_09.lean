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
def q11EdgeS001G039082F00U : Rat := ((14538519005307586818189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082F00LogArgument : Rat := ((211857190038266176259953622014613632941239721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082F00AtanArgument : Rat := ((4846173001769195606063 : Rat) / 233012915850000000000)
theorem q11EdgeS001G039082F00U_exact : q11EdgeS001G039082X + frequencyEdge 0 = q11EdgeS001G039082F00U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 2 + (1 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (14538519005307586818189 : Int) * 5018636378809567805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G039082X + frequencyEdge 0) = N3.frac (14538519005307586818189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082F00U = N3.frac (14538519005307586818189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14538519005307586818189 : Int) * 5018636378809567805000 = (14538519005307586818189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X + frequencyEdge 0) = q11EdgeS001G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082F00LogArgument_exact : q11EdgeS001G039082F00U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082F00LogArgument := by
  have hBridge1 : q11EdgeS001G039082F00U = N3.frac (14538519005307586818189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14538519005307586818189 : Int) * (14538519005307586818189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (211368534867689903628951122014613632941239721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082F00U * q11EdgeS001G039082F00U) = N3.frac (211368534867689903628951122014613632941239721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00U ^ 2) = (q11EdgeS001G039082F00U * q11EdgeS001G039082F00U) := pow_two q11EdgeS001G039082F00U
  have hBridge8 : (q11EdgeS001G039082F00U ^ 2) = N3.frac (211368534867689903628951122014613632941239721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211368534867689903628951122014613632941239721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082F00U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082F00LogArgument = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 = (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082F00U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082F00AtanArgument_exact : q11EdgeS001G039082F00U / q11EdgeS001G039082Y = q11EdgeS001G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G039082F00U = N3.frac (14538519005307586818189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14538519005307586818189 : Int) * 1003727275761913561 * (233012915850000000000 : Int) = (4846173001769195606063 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082F00U / q11EdgeS001G039082Y) = N3.frac (4846173001769195606063) (233012915850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082F00AtanArgument = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hInt10 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4846173001769195606063 : Int) * 233012915850000000000 = (4846173001769195606063 : Int) * 233012915850000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082F00U / q11EdgeS001G039082Y) = q11EdgeS001G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082F00LogK : Int := 3
def q11EdgeS001G039082F00LogDown : Rat := ((1156063225787 : Rat) / 1099511627776)
def q11EdgeS001G039082F00LogUp : Rat := ((289015806447 : Rat) / 274877906944)
def q11EdgeS001G039082F00LogY : Rat := ((56551598011 : Rat) / 2255574853563)
theorem q11EdgeS001G039082F00LogK_exact : logRed q11EdgeS001G039082F00LogArgument = q11EdgeS001G039082F00LogK := by
  have hBridge1 : q11EdgeS001G039082F00LogArgument = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8602321430644833310194351440387837100750681 : Int) * 211857190038266176259953622014613632941239721 + (-72358143096588062112594009065071136828374475 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082F00LogArgument.num = (211857190038266176259953622014613632941239721 : Int) ∧ q11EdgeS001G039082F00LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (8602321430644833310194351440387837100750681) (-72358143096588062112594009065071136828374475) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211857190038266176259953622014613632941239721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211857190038266176259953622014613632941239721 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211857190038266176259953622014613632941239721 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201493688821686494063332964887140144200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211857190038266176259953622014613632941239721 : Int) * 1 * (201493688821686494063332964887140144200000000 : Int) = (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082F00LogArgument / pow2z (3 : Int)) = N3.frac (211857190038266176259953622014613632941239721) (201493688821686494063332964887140144200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201493688821686494063332964887140144200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201493688821686494063332964887140144199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211857190038266176259953622014613632941239721 : Int) * 3 ≤ (4 : Int) * 201493688821686494063332964887140144200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170403185171947447473470993504719677976280837 rfl
  have hBridge42 : (q11EdgeS001G039082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201493688821686494063332964887140144200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201493688821686494063332964887140144199999999 rfl
  have hInt45 : (2 : Int) * 201493688821686494063332964887140144200000000 ≤ (211857190038266176259953622014613632941239721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232584192471425540653194936269560610423719163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211857190038266176259953622014613632941239721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G039082F00LogDown_exact : rdn (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK) = q11EdgeS001G039082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogArgument = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201493688821686494063332964887140144200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211857190038266176259953622014613632941239721 : Int) * 1 * (201493688821686494063332964887140144200000000 : Int) = (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK) = N3.frac (211857190038266176259953622014613632941239721) (201493688821686494063332964887140144200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201493688821686494063332964887140144200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156063225787 : Int) * 201493688821686494063332964887140144200000000 ≤ (211857190038266176259953622014613632941239721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102543819877602199472824517947121710738090496 rfl
  have hInt18 : (211857190038266176259953622014613632941239721 : Int) * 1099511627776 < ((1156063225787 : Int)+1) * 201493688821686494063332964887140144200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98949868944084294590508446940018433461909503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK)) = N3.frac (1156063225787) 1099511627776 := root129_rdn_cert (1156063225787 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F00LogDown = N3.frac (1156063225787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156063225787 : Int) * 1099511627776 = (1156063225787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK)) = q11EdgeS001G039082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F00LogUp_exact : rup (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK) = q11EdgeS001G039082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogArgument = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201493688821686494063332964887140144200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211857190038266176259953622014613632941239721 : Int) * 1 * (201493688821686494063332964887140144200000000 : Int) = (211857190038266176259953622014613632941239721 : Int) * 25186711102710811757916620610892518025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK) = N3.frac (211857190038266176259953622014613632941239721) (201493688821686494063332964887140144200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201493688821686494063332964887140144200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156063225788 : Int)-1) * 201493688821686494063332964887140144200000000 < (211857190038266176259953622014613632941239721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102543819877602199472824517947121710738090495 rfl
  have hInt18 : (211857190038266176259953622014613632941239721 : Int) * 1099511627776 ≤ (1156063225788 : Int) * 201493688821686494063332964887140144200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98949868944084294590508446940018433461909504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK)) = N3.frac (1156063225788) 1099511627776 := root129_rup_cert (1156063225788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F00LogUp = N3.frac (289015806447) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156063225788 : Int) * 274877906944 = (289015806447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082F00LogArgument / pow2z q11EdgeS001G039082F00LogK)) = q11EdgeS001G039082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F00LogY_exact : logCoordinate q11EdgeS001G039082F00LogDown = q11EdgeS001G039082F00LogY := by
  have hBridge1 : q11EdgeS001G039082F00LogDown = N3.frac (1156063225787) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156063225787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56551598011 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082F00LogDown - (1 : Rat)) = N3.frac (56551598011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156063225787 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255574853563 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082F00LogDown + (1 : Rat)) = N3.frac (2255574853563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56551598011 : Int) * 1099511627776 * (2255574853563 : Int) = (56551598011 : Int) * 1099511627776 * (2255574853563 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082F00LogDown - (1 : Rat)) / (q11EdgeS001G039082F00LogDown + (1 : Rat))) = N3.frac (56551598011) (2255574853563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082F00LogDown = ((q11EdgeS001G039082F00LogDown - (1 : Rat)) / (q11EdgeS001G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082F00LogDown = N3.frac (56551598011) (2255574853563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt23 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56551598011 : Int) * 2255574853563 = (56551598011 : Int) * 2255574853563 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082F00LogDown = q11EdgeS001G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082F00LogH0 : Rat := ((145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372 : Rat) / 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985)
def q11EdgeS001G039082F00LogH1 : Rat := ((9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747 : Rat) / 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065)
def q11EdgeS001G039082F00LogH2 : Rat := ((1127163017487621295450186819540919645194078146871633873531315694677296813152 : Rat) / 5633284500201395360300642630161929454615502398575981819732700268920232528385)
def q11EdgeS001G039082F00LogH3 : Rat := ((31651299215238486029626995453852211954965794630095 : Rat) / 221450768856985423884192895480398677074048549749333)
def q11EdgeS001G039082F00LogH4 : Rat := ((691266418141007623261108 : Rat) / 6218199680031470870193851)
def q11EdgeS001G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F00LogP1 : Rat := ((3198083237597739156121 : Rat) / 5087617920025748893794969)
def q11EdgeS001G039082F00LogP2 : Rat := ((10227736394603637319935484186114245211766641 : Rat) / 25883856100167127466983585186020624593070609710961)
def q11EdgeS001G039082F00LogP3 : Rat := ((32709152322150228293651695126985934186229879176875173930918759561 : Rat) / 131687170134578073357677360185603545692310445680996977604141045247485955209)
def q11EdgeS001G039082F00LogP4 : Rat := ((104606591757499810008125924698683164482472753058813744627631837524090056647200240422881 : Rat) / 669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521)
def q11EdgeS001G039082F00LogP5 : Rat := ((334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601 : Rat) / 3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849)
def q11EdgeS001G039082F00LogP6 : Rat := ((1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721 : Rat) / 17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681)
theorem q11EdgeS001G039082F00LogH6_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 6 0 = q11EdgeS001G039082F00LogH6 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082F00LogH5_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 5 1 = q11EdgeS001G039082F00LogH5 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5087617920025748893794969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH6)) = q11EdgeS001G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 5 0 q11EdgeS001G039082F00LogH6 q11EdgeS001G039082F00LogH5 q11EdgeS001G039082F00LogH6_exact hBridge32
theorem q11EdgeS001G039082F00LogH4_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 4 2 = q11EdgeS001G039082F00LogH4 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH4 = N3.frac (691266418141007623261108) (6218199680031470870193851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55963797120283237831744659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (1 : Int) * (55963797120283237831744659 : Int) = (3198083237597739156121 : Int) * 5087617920025748893794969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH5) = N3.frac (3198083237597739156121) (55963797120283237831744659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55963797120283237831744659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6218199680031470870193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55963797120283237831744659 + (3198083237597739156121 : Int) * 9) * (6218199680031470870193851 : Int) = (691266418141007623261108 : Int) * 9 * 55963797120283237831744659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH5)) = N3.frac (691266418141007623261108) (6218199680031470870193851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6218199680031470870193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6218199680031470870193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (691266418141007623261108 : Int) * 6218199680031470870193851 = (691266418141007623261108 : Int) * 6218199680031470870193851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH5)) = q11EdgeS001G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 4 1 q11EdgeS001G039082F00LogH5 q11EdgeS001G039082F00LogH4 q11EdgeS001G039082F00LogH5_exact hBridge32
theorem q11EdgeS001G039082F00LogH3_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 3 3 = q11EdgeS001G039082F00LogH3 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH3 = N3.frac (31651299215238486029626995453852211954965794630095) (221450768856985423884192895480398677074048549749333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH4 = N3.frac (691266418141007623261108) (6218199680031470870193851) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6218199680031470870193851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31635824122426489126313270782914096724864078535619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (691266418141007623261108 : Int) * (31635824122426489126313270782914096724864078535619 : Int) = (2210727544570986187674952991159318585959442068 : Int) * 5087617920025748893794969 * 6218199680031470870193851 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH4) = N3.frac (2210727544570986187674952991159318585959442068) (31635824122426489126313270782914096724864078535619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31635824122426489126313270782914096724864078535619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221450768856985423884192895480398677074048549749333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31635824122426489126313270782914096724864078535619 + (2210727544570986187674952991159318585959442068 : Int) * 7) * (221450768856985423884192895480398677074048549749333 : Int) = (31651299215238486029626995453852211954965794630095 : Int) * 7 * 31635824122426489126313270782914096724864078535619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH4)) = N3.frac (31651299215238486029626995453852211954965794630095) (221450768856985423884192895480398677074048549749333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221450768856985423884192895480398677074048549749333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221450768856985423884192895480398677074048549749333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31651299215238486029626995453852211954965794630095 : Int) * 221450768856985423884192895480398677074048549749333 = (31651299215238486029626995453852211954965794630095 : Int) * 221450768856985423884192895480398677074048549749333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH4)) = q11EdgeS001G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 3 2 q11EdgeS001G039082F00LogH4 q11EdgeS001G039082F00LogH3 q11EdgeS001G039082F00LogH4_exact hBridge32
theorem q11EdgeS001G039082F00LogH2_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 2 4 = q11EdgeS001G039082F00LogH2 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH2 = N3.frac (1127163017487621295450186819540919645194078146871633873531315694677296813152) (5633284500201395360300642630161929454615502398575981819732700268920232528385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH3 = N3.frac (31651299215238486029626995453852211954965794630095) (221450768856985423884192895480398677074048549749333) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221450768856985423884192895480398677074048549749333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1126656900040279072060128526032385890923100479715196363946540053784046505677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (31651299215238486029626995453852211954965794630095 : Int) * (1126656900040279072060128526032385890923100479715196363946540053784046505677 : Int) = (101223489468444678011658701706750854195533431287501916955128178650061495 : Int) * 5087617920025748893794969 * 221450768856985423884192895480398677074048549749333 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH3) = N3.frac (101223489468444678011658701706750854195533431287501916955128178650061495) (1126656900040279072060128526032385890923100479715196363946540053784046505677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1126656900040279072060128526032385890923100479715196363946540053784046505677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5633284500201395360300642630161929454615502398575981819732700268920232528385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1126656900040279072060128526032385890923100479715196363946540053784046505677 + (101223489468444678011658701706750854195533431287501916955128178650061495 : Int) * 5) * (5633284500201395360300642630161929454615502398575981819732700268920232528385 : Int) = (1127163017487621295450186819540919645194078146871633873531315694677296813152 : Int) * 5 * 1126656900040279072060128526032385890923100479715196363946540053784046505677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH3)) = N3.frac (1127163017487621295450186819540919645194078146871633873531315694677296813152) (5633284500201395360300642630161929454615502398575981819732700268920232528385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5633284500201395360300642630161929454615502398575981819732700268920232528385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5633284500201395360300642630161929454615502398575981819732700268920232528385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1127163017487621295450186819540919645194078146871633873531315694677296813152 : Int) * 5633284500201395360300642630161929454615502398575981819732700268920232528385 = (1127163017487621295450186819540919645194078146871633873531315694677296813152 : Int) * 5633284500201395360300642630161929454615502398575981819732700268920232528385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH3)) = q11EdgeS001G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 2 3 q11EdgeS001G039082F00LogH3 q11EdgeS001G039082F00LogH2 q11EdgeS001G039082F00LogH3_exact hBridge32
theorem q11EdgeS001G039082F00LogH1_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 1 5 = q11EdgeS001G039082F00LogH1 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH1 = N3.frac (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747) (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH2 = N3.frac (1127163017487621295450186819540919645194078146871633873531315694677296813152) (5633284500201395360300642630161929454615502398575981819732700268920232528385) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5633284500201395360300642630161929454615502398575981819732700268920232528385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (1127163017487621295450186819540919645194078146871633873531315694677296813152 : Int) * (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) = (3604761152267248990867317554798182639163355154524775286519456645379560144218182621534919094103392 : Int) * 5087617920025748893794969 * 5633284500201395360300642630161929454615502398575981819732700268920232528385 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH2) = N3.frac (3604761152267248990867317554798182639163355154524775286519456645379560144218182621534919094103392) (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 + (3604761152267248990867317554798182639163355154524775286519456645379560144218182621534919094103392 : Int) * 3) * (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) = (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747 : Int) * 3 * 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH2)) = N3.frac (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747) (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747 : Int) * 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 = (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747 : Int) * 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH2)) = q11EdgeS001G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 1 4 q11EdgeS001G039082F00LogH2 q11EdgeS001G039082F00LogH1 q11EdgeS001G039082F00LogH2_exact hBridge32
theorem q11EdgeS001G039082F00LogH0_exact : hsum (q11EdgeS001G039082F00LogY ^ 2) 0 6 = q11EdgeS001G039082F00LogH0 := by
  have hBridge1 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt2 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge6 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge8 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F00LogH0 = N3.frac (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372) (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F00LogH1 = N3.frac (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747) (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065) := rfl
  have hInt19 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3198083237597739156121 : Int) * (9556937818428238411785179579605280035364422147839787912511420500874441673829224166685452639315001747 : Int) * (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) = (30563882639879254898857852009427423700837427287812580215994553604836888426775131316883755121613416151977476370747420743387 : Int) * 5087617920025748893794969 * 28659999171827913488382936786151445558175776378055789411674703132687186341055017952191753160662695065 := rfl
  have hBridge23 : ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH1) = N3.frac (30563882639879254898857852009427423700837427287812580215994553604836888426775131316883755121613416151977476370747420743387) (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 + (30563882639879254898857852009427423700837427287812580215994553604836888426775131316883755121613416151977476370747420743387 : Int) * 1) * (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) = (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372 : Int) * 1 * 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH1)) = N3.frac (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372) (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372 : Int) * 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 = (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372 : Int) * 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F00LogY ^ 2) * q11EdgeS001G039082F00LogH1)) = q11EdgeS001G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 0 5 q11EdgeS001G039082F00LogH1 q11EdgeS001G039082F00LogH0 q11EdgeS001G039082F00LogH1_exact hBridge32
theorem q11EdgeS001G039082F00LogP0_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F00LogP0 := by
  have hBridge1 : q11EdgeS001G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082F00LogP1_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F00LogP1 := by
  have hBridge1 : q11EdgeS001G039082F00LogP1 = N3.frac (3198083237597739156121) (5087617920025748893794969) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3198083237597739156121 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 1 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP0 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3198083237597739156121 : Int) * 5087617920025748893794969 = (3198083237597739156121 : Int) * 5087617920025748893794969 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP0 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 0 q11EdgeS001G039082F00LogP0 q11EdgeS001G039082F00LogP1 q11EdgeS001G039082F00LogP0_exact hBridge19
theorem q11EdgeS001G039082F00LogP2_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F00LogP2 := by
  have hBridge1 : q11EdgeS001G039082F00LogP2 = N3.frac (10227736394603637319935484186114245211766641) (25883856100167127466983585186020624593070609710961) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP1 = N3.frac (3198083237597739156121) (5087617920025748893794969) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25883856100167127466983585186020624593070609710961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3198083237597739156121 : Int) * (3198083237597739156121 : Int) * (25883856100167127466983585186020624593070609710961 : Int) = (10227736394603637319935484186114245211766641 : Int) * 5087617920025748893794969 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP1 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (10227736394603637319935484186114245211766641) (25883856100167127466983585186020624593070609710961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25883856100167127466983585186020624593070609710961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25883856100167127466983585186020624593070609710961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10227736394603637319935484186114245211766641 : Int) * 25883856100167127466983585186020624593070609710961 = (10227736394603637319935484186114245211766641 : Int) * 25883856100167127466983585186020624593070609710961 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP1 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 1 q11EdgeS001G039082F00LogP1 q11EdgeS001G039082F00LogP2 q11EdgeS001G039082F00LogP1_exact hBridge19
theorem q11EdgeS001G039082F00LogP3_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F00LogP3 := by
  have hBridge1 : q11EdgeS001G039082F00LogP3 = N3.frac (32709152322150228293651695126985934186229879176875173930918759561) (131687170134578073357677360185603545692310445680996977604141045247485955209) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP2 = N3.frac (10227736394603637319935484186114245211766641) (25883856100167127466983585186020624593070609710961) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (25883856100167127466983585186020624593070609710961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131687170134578073357677360185603545692310445680996977604141045247485955209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10227736394603637319935484186114245211766641 : Int) * (3198083237597739156121 : Int) * (131687170134578073357677360185603545692310445680996977604141045247485955209 : Int) = (32709152322150228293651695126985934186229879176875173930918759561 : Int) * 25883856100167127466983585186020624593070609710961 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP2 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (32709152322150228293651695126985934186229879176875173930918759561) (131687170134578073357677360185603545692310445680996977604141045247485955209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131687170134578073357677360185603545692310445680996977604141045247485955209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131687170134578073357677360185603545692310445680996977604141045247485955209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32709152322150228293651695126985934186229879176875173930918759561 : Int) * 131687170134578073357677360185603545692310445680996977604141045247485955209 = (32709152322150228293651695126985934186229879176875173930918759561 : Int) * 131687170134578073357677360185603545692310445680996977604141045247485955209 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP2 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 2 q11EdgeS001G039082F00LogP2 q11EdgeS001G039082F00LogP3 q11EdgeS001G039082F00LogP2_exact hBridge19
theorem q11EdgeS001G039082F00LogP4_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F00LogP4 := by
  have hBridge1 : q11EdgeS001G039082F00LogP4 = N3.frac (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881) (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP3 = N3.frac (32709152322150228293651695126985934186229879176875173930918759561) (131687170134578073357677360185603545692310445680996977604141045247485955209) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (131687170134578073357677360185603545692310445680996977604141045247485955209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32709152322150228293651695126985934186229879176875173930918759561 : Int) * (3198083237597739156121 : Int) * (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 : Int) = (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881 : Int) * 131687170134578073357677360185603545692310445680996977604141045247485955209 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP3 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881) (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881 : Int) * 669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 = (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881 : Int) * 669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP3 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 3 q11EdgeS001G039082F00LogP3 q11EdgeS001G039082F00LogP4 q11EdgeS001G039082F00LogP3_exact hBridge19
theorem q11EdgeS001G039082F00LogP5_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F00LogP5 := by
  have hBridge1 : q11EdgeS001G039082F00LogP5 = N3.frac (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601) (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP4 = N3.frac (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881) (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104606591757499810008125924698683164482472753058813744627631837524090056647200240422881 : Int) * (3198083237597739156121 : Int) * (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 : Int) = (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601 : Int) * 669974006614159016611549171624319506554758408837667804428759294010869291089597822259027995963543521 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP4 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601) (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601 : Int) * 3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 = (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601 : Int) * 3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP4 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 4 q11EdgeS001G039082F00LogP4 q11EdgeS001G039082F00LogP5 q11EdgeS001G039082F00LogP4_exact hBridge19
theorem q11EdgeS001G039082F00LogP6_exact : (q11EdgeS001G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F00LogP6 := by
  have hBridge1 : q11EdgeS001G039082F00LogP6 = N3.frac (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721) (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681) := rfl
  have hBridge2 : q11EdgeS001G039082F00LogP5 = N3.frac (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601) (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849) := rfl
  have hBridge3 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hInt4 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge8 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge10 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge9.trans hBridge8
  have hInt11 : (3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (334540587641889967299494244271057924687603557804335814907579135788336645782113684347490075673478201119604601 : Int) * (3198083237597739156121 : Int) * (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 : Int) = (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721 : Int) * 3408571762001645028184193083384810810814606214662310019535152247757300266128301967531784371252398905455003260946214482345849 * 5087617920025748893794969 := rfl
  have hBridge15 : (q11EdgeS001G039082F00LogP5 * (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721) (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721 : Int) * 17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 = (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721 : Int) * 17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 := rfl
  have hBridge19 : (q11EdgeS001G039082F00LogP5 * (q11EdgeS001G039082F00LogY ^ 2)) = q11EdgeS001G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00LogY ^ 2) 5 q11EdgeS001G039082F00LogP5 q11EdgeS001G039082F00LogP6 q11EdgeS001G039082F00LogP5_exact hBridge19
def q11EdgeS001G039082F00LogPositive : QI := ⟨((2341515451823 : Rat) / 1099511627776), ((146344715739 : Rat) / 68719476736)⟩
theorem q11EdgeS001G039082F00LogPositive_exact : logPos q11EdgeS001G039082F00LogArgument q11EdgeS001G039082F00LogK = q11EdgeS001G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082F00LogArgument q11EdgeS001G039082F00LogK q11EdgeS001G039082F00LogDown q11EdgeS001G039082F00LogUp q11EdgeS001G039082F00LogY q11EdgeS001G039082F00LogH0 q11EdgeS001G039082F00LogP6 q11EdgeS001G039082F00LogPositive
    q11EdgeS001G039082F00LogDown_exact q11EdgeS001G039082F00LogUp_exact q11EdgeS001G039082F00LogY_exact q11EdgeS001G039082F00LogH0_exact q11EdgeS001G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00LogDown = N3.frac (1156063225787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082F00LogUp = N3.frac (289015806447) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082F00LogY = N3.frac (56551598011) (2255574853563) := rfl
  have hBridge7 : q11EdgeS001G039082F00LogH0 = N3.frac (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372) (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985) := rfl
  have hBridge8 : q11EdgeS001G039082F00LogP6 = N3.frac (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721) (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156063225787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156063225786 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255574853563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255574853562 rfl
  have hInt15 : (0 : Int) * 2255574853563 ≤ (56551598011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56551598011 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G039082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56551598011 : Int) * (145841689257154694349444895307915223219658992165619963415886396263222681606137470409065437414252011038393783639069922498871372 : Int) * (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) = (8247580584115789480491380880449201769985488477451538505691733892721221633567730056977876346844659010491579939477990971077098430540041092 : Int) * 2255574853563 * 145811125374514815094546037455905795795958154738332150835670401709617844717710695277748553659130397622241806162699175078127985 := rfl
  have hBridge21 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0) = N3.frac (8247580584115789480491380880449201769985488477451538505691733892721221633567730056977876346844659010491579939477990971077098430540041092) (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8247580584115789480491380880449201769985488477451538505691733892721221633567730056977876346844659010491579939477990971077098430540041092 : Int) * (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) = (16495161168231578960982761760898403539970976954903077011383467785442443267135460113955752693689318020983159878955981942154196861080082184 : Int) * 1 * 328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) = N3.frac (16495161168231578960982761760898403539970976954903077011383467785442443267135460113955752693689318020983159878955981942154196861080082184) (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39115075633768783755634193321320315343630435256871679586248875690742577867548427236125388700024008399453008893693772548770374998448298088398229183600729057455403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56551598011 : Int) * (1069888645633625671964277451584389608040112202602284618766424472053379411221731345064077621752767004843009397204295008590928912721 : Int) * (39115075633768783755634193321320315343630435256871679586248875690742577867548427236125388700024008399453008893693772548770374998448298088398229183600729057455403 : Int) = (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 2255574853563 * 17341510778053311267161116500490000255316095738157583407703542185308041123661170770954746743657052991082485729288423257297678652826204835711154233681 := rfl
  have hBridge31 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) = N3.frac (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931) (39115075633768783755634193321320315343630435256871679586248875690742577867548427236125388700024008399453008893693772548770374998448298088398229183600729057455403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255574853563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56551598011 : Int) * (56551598011 : Int) * (5087617920025748893794969 : Int) = (3198083237597739156121 : Int) * 2255574853563 * 2255574853563 := rfl
  have hBridge36 : (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) = N3.frac (3198083237597739156121) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G039082F00LogY ^ 2) = (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogY) := pow_two q11EdgeS001G039082F00LogY
  have hBridge38 : (q11EdgeS001G039082F00LogY ^ 2) = N3.frac (3198083237597739156121) (5087617920025748893794969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5087617920025748893794969 - (3198083237597739156121 : Int) * 1) * (5087617920025748893794969 : Int) = (5084419836788151154638848 : Int) * 1 * 5087617920025748893794969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2)) = N3.frac (5084419836788151154638848) (5087617920025748893794969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39115075633768783755634193321320315343630435256871679586248875690742577867548427236125388700024008399453008893693772548770374998448298088398229183600729057455403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5087617920025748893794969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39090487846382208428366370612352288196579244088283899627320454051464312692687651869266188748069540610574326496661059105592954158989524391812350833253213301374976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5084419836788151154638848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 5087617920025748893794969 * (39090487846382208428366370612352288196579244088283899627320454051464312692687651869266188748069540610574326496661059105592954158989524391812350833253213301374976 : Int) = (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 39115075633768783755634193321320315343630435256871679586248875690742577867548427236125388700024008399453008893693772548770374998448298088398229183600729057455403 * (5084419836788151154638848 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))) = N3.frac (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931) (39090487846382208428366370612352288196579244088283899627320454051464312692687651869266188748069540610574326496661059105592954158989524391812350833253213301374976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39090487846382208428366370612352288196579244088283899627320454051464312692687651869266188748069540610574326496661059105592954158989524391812350833253213301374976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * (19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 : Int) = (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 1 * 39090487846382208428366370612352288196579244088283899627320454051464312692687651869266188748069540610574326496661059105592954158989524391812350833253213301374976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2)))) = N3.frac (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931) (19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G039082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G039082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G039082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G039082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((289015806447 : Int) * 1099511627776 - (1156063225787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156063225787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156063225787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156063225787 : Int) = (1 : Int) * 1099511627776 * (1156063225787 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) / q11EdgeS001G039082F00LogDown) = N3.frac (1) (1156063225787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16495161168231578960982761760898403539970976954903077011383467785442443267135460113955752693689318020983159878955981942154196861080082184 : Int) * 19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 - (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555) * (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) = (377407460946484140418530836614631189167868707467373734875165300549794930260401892935643657381003531248273523873696868293357748659980763376942686566076790019674709 : Int) * 328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 * 19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) = N3.frac (377407460946484140418530836614631189167868707467373734875165300549794930260401892935643657381003531248273523873696868293357748659980763376942686566076790019674709) (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G039082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((377407460946484140418530836614631189167868707467373734875165300549794930260401892935643657381003531248273523873696868293357748659980763376942686566076790019674709 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) * (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Int) = (1528266567331679496382410558636933146146834959003011600952294831880852723616645870358700452246848438183835396781274159488307211721920682606147036510608314061346450788092976287813 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogK : Rat) * L2.lo)) = N3.frac (1528266567331679496382410558636933146146834959003011600952294831880852723616645870358700452246848438183835396781274159488307211721920682606147036510608314061346450788092976287813) (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16495161168231578960982761760898403539970976954903077011383467785442443267135460113955752693689318020983159878955981942154196861080082184 : Int) * 19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 + (60503912604406029385373571194071916156690278844900187870687223447355616197475213413502046701863388884826357594192718568488003413275296197931 : Int) * 328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555) * (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) = (377407460946484140465118849320023831794606357286809110315816815260368074920831054990107481853059445576670099834131677734674044007509156674678449194298768092081579 : Int) * 328887907764477487589054700434566628421991295901189235704022094413104654947841974573706609532028094434710025327206822779669428850547260555 * 19545243923191104214183185306176144098289622044141949813660227025732156346343825934633094374034770305287163248330529552796477079494762195906175416626606650687488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) = N3.frac (377407460946484140465118849320023831794606357286809110315816815260368074920831054990107481853059445576670099834131677734674044007509156674678449194298768092081579) (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156063225787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((377407460946484140465118849320023831794606357286809110315816815260368074920831054990107481853059445576670099834131677734674044007509156674678449194298768092081579 : Int) * 1156063225787 + (1 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) * (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) = (377407460952993229883914193968988502480452816634290162643665979821624570987642641171963283606214620419525484293064164131711184500719131507542139025761189741243819 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 * 1156063225787 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) / q11EdgeS001G039082F00LogDown)) = N3.frac (377407460952993229883914193968988502480452816634290162643665979821624570987642641171963283606214620419525484293064164131711184500719131507542139025761189741243819) (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G039082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((377407460952993229883914193968988502480452816634290162643665979821624570987642641171963283606214620419525484293064164131711184500719131507542139025761189741243819 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880) * (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Int) = (1528266567332300251529196114866109003564891989508721237087589287669733414454698458864544593902316254357937530000170782674510225084095682774382756523893078356718530885883096477627 : Int) * 7524918910428575122460526342877815477841504486994650678259187404906880193342372984833741334003386567535557850607253877826643675605483445423877535401243560514682880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) / q11EdgeS001G039082F00LogDown)) + ((q11EdgeS001G039082F00LogK : Rat) * L2.hi)) = N3.frac (1528266567332300251529196114866109003564891989508721237087589287669733414454698458864544593902316254357937530000170782674510225084095682774382756523893078356718530885883096477627) (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341515451823 : Int) * 717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 ≤ (1528266567331679496382410558636933146146834959003011600952294831880852723616645870358700452246848438183835396781274159488307211721920682606147036510608314061346450788092976287813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19972113109342830131289705492997228781882584207243732626216493972717577047899205719986092830495805155683275241029100040684385892165398200348091960385320072386397045841501093888 rfl
  have hInt114 : (1528266567331679496382410558636933146146834959003011600952294831880852723616645870358700452246848438183835396781274159488307211721920682606147036510608314061346450788092976287813 : Int) * 1099511627776 < ((2341515451823 : Int)+1) * 717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697660076682200665281587028561359868637999664384622825282717851740600312484416333147367473721035659186010397950733240297702500285420532187518646874114378615613602954158498906111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogK : Rat) * L2.lo))) = N3.frac (2341515451823) 1099511627776 := root129_rdn_cert (2341515451823 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341515451824 : Int)-1) * 717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 < (1528266567332300251529196114866109003564891989508721237087589287669733414454698458864544593902316254357937530000170782674510225084095682774382756523893078356718530885883096477627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702499615001859573678013198181367375315573073333520582126491078375328766998899086276932025197472915938711957372807866681997448642095760074459626985426771976654707358914735767551 rfl
  have hInt118 : (1528266567332300251529196114866109003564891989508721237087589287669733414454698458864544593902316254357937530000170782674510225084095682774382756523893078356718530885883096477627 : Int) * 1099511627776 ≤ (2341515451824 : Int) * 717632189791543495412876734054357097419882248591866557908934345713317889532315538867353566551531464341693673191762340338386886177585930387866738834499698688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15132574789683921734863535872989722104309175258345975782443267337989122533416452590421541354058548402981715818954473656389437535490170313407111849072926711345292641085264232448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) / q11EdgeS001G039082F00LogDown)) + ((q11EdgeS001G039082F00LogK : Rat) * L2.hi))) = N3.frac (2341515451824) 1099511627776 := root129_rup_cert (2341515451824 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G039082F00LogPositive.lo = N3.frac (2341515451823) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G039082F00LogPositive.hi = N3.frac (146344715739) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341515451823 : Int) * 1099511627776 = (2341515451823 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogK : Rat) * L2.lo))) = q11EdgeS001G039082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341515451824 : Int) * 68719476736 = (146344715739 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F00LogY * q11EdgeS001G039082F00LogP6) / ((1 : Rat) - (q11EdgeS001G039082F00LogY ^ 2))))) + ((q11EdgeS001G039082F00LogUp - q11EdgeS001G039082F00LogDown) / q11EdgeS001G039082F00LogDown)) + ((q11EdgeS001G039082F00LogK : Rat) * L2.hi))) = q11EdgeS001G039082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G039082F00LogValue : QI := ⟨((2341515451823 : Rat) / 1099511627776), ((146344715739 : Rat) / 68719476736)⟩
theorem q11EdgeS001G039082F00LogValue_exact : logI q11EdgeS001G039082F00LogArgument = q11EdgeS001G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082F00LogArgument q11EdgeS001G039082F00LogK q11EdgeS001G039082F00LogPositive q11EdgeS001G039082F00LogValue q11EdgeS001G039082F00LogK_exact q11EdgeS001G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00LogArgument = N3.frac (211857190038266176259953622014613632941239721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (211857190038266176259953622014613632941239721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211857190038266176259953622014613632941239720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F00LogPositive.lo = N3.frac (2341515451823) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082F00LogPositive.hi = N3.frac (146344715739) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G039082F00LogValue.lo = N3.frac (2341515451823) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082F00LogValue.hi = N3.frac (146344715739) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2341515451823 : Int) * 1099511627776 = (2341515451823 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082F00LogPositive.lo = q11EdgeS001G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146344715739 : Int) * 68719476736 = (146344715739 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G039082F00LogPositive.hi = q11EdgeS001G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082F00AtanMagnitude : Rat := ((4846173001769195606063 : Rat) / 233012915850000000000)
def q11EdgeS001G039082F00AtanReduced : Rat := ((233012915850000000000 : Rat) / 4846173001769195606063)
def q11EdgeS001G039082F00AtanRatio : Rat := ((233012915850000000000 : Rat) / 4846173001769195606063)
def q11EdgeS001G039082F00AtanDown : Rat := ((3304158899 : Rat) / 68719476736)
def q11EdgeS001G039082F00AtanUp : Rat := ((52866542385 : Rat) / 1099511627776)
def q11EdgeS001G039082F00AtanIndex : Nat := 0
theorem q11EdgeS001G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082F00AtanArgument = q11EdgeS001G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082F00AtanArgument = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (0 : Int) * 233012915850000000000 ≤ (4846173001769195606063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4846173001769195606063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082F00AtanMagnitude = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4846173001769195606063 : Int) * 233012915850000000000 = (4846173001769195606063 : Int) * 233012915850000000000 := rfl
  have hBridge11 : q11EdgeS001G039082F00AtanArgument = q11EdgeS001G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082F00AtanMagnitude = q11EdgeS001G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G039082F00AtanMagnitude = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (1 : Int) * 233012915850000000000 < (4846173001769195606063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4613160085919195606062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 233012915850000000000 * (4846173001769195606063 : Int) = (233012915850000000000 : Int) * 1 * (4846173001769195606063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082F00AtanMagnitude) = N3.frac (233012915850000000000) (4846173001769195606063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082F00AtanReduced = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hInt14 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (233012915850000000000 : Int) * 4846173001769195606063 = (233012915850000000000 : Int) * 4846173001769195606063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082F00AtanMagnitude) = q11EdgeS001G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082F00AtanIndex_exact : atIdx q11EdgeS001G039082F00AtanReduced = q11EdgeS001G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G039082F00AtanReduced = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4846173001769195606063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846173001769195606062 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (233012915850000000000 : Int) * 8 < (1 : Int) * 4846173001769195606063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982069674969195606062 rfl
  have hBridge13 : q11EdgeS001G039082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082F00AtanIndex]
theorem q11EdgeS001G039082F00AtanRatio_exact : (q11EdgeS001G039082F00AtanReduced - (q11EdgeS001G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082F00AtanReduced * ((q11EdgeS001G039082F00AtanIndex : Rat) / 4)) = q11EdgeS001G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G039082F00AtanReduced = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((233012915850000000000 : Int) * 1 - (0 : Int) * 4846173001769195606063) * (4846173001769195606063 : Int) = (233012915850000000000 : Int) * 4846173001769195606063 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082F00AtanReduced - ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (233012915850000000000) (4846173001769195606063) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233012915850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4846173001769195606063 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082F00AtanReduced * ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082F00AtanReduced * ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (233012915850000000000 : Int) * 1 * (4846173001769195606063 : Int) = (233012915850000000000 : Int) * 4846173001769195606063 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F00AtanReduced - ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F00AtanReduced * ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (233012915850000000000) (4846173001769195606063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082F00AtanRatio = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hInt35 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4846173001769195606063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (233012915850000000000 : Int) * 4846173001769195606063 = (233012915850000000000 : Int) * 4846173001769195606063 := rfl
  have hBridge38 : ((q11EdgeS001G039082F00AtanReduced - ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F00AtanReduced * ((q11EdgeS001G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082F00AtanDown_exact : rdn q11EdgeS001G039082F00AtanRatio = q11EdgeS001G039082F00AtanDown := by
  have hBridge1 : q11EdgeS001G039082F00AtanRatio = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hInt2 : 0 < (4846173001769195606063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52866542384 : Int) * 4846173001769195606063 ≤ (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837924156083843125808 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 < ((52866542384 : Int)+1) * 4846173001769195606063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4008248845685352480254 rfl
  have hBridge5 : (rdn q11EdgeS001G039082F00AtanRatio) = N3.frac (52866542384) 1099511627776 := root129_rdn_cert (52866542384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52866542384 : Int) * 68719476736 = (3304158899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082F00AtanRatio) = q11EdgeS001G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082F00AtanUp_exact : rup q11EdgeS001G039082F00AtanRatio = q11EdgeS001G039082F00AtanUp := by
  have hBridge1 : q11EdgeS001G039082F00AtanRatio = N3.frac (233012915850000000000) (4846173001769195606063) := rfl
  have hInt2 : 0 < (4846173001769195606063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52866542385 : Int)-1) * 4846173001769195606063 < (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837924156083843125807 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 ≤ (52866542385 : Int) * 4846173001769195606063 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4008248845685352480255 rfl
  have hBridge5 : (rup q11EdgeS001G039082F00AtanRatio) = N3.frac (52866542385) 1099511627776 := root129_rup_cert (52866542385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F00AtanUp = N3.frac (52866542385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52866542385 : Int) * 1099511627776 = (52866542385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082F00AtanRatio) = q11EdgeS001G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082F00AtanH0 : Rat := ((8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS001G039082F00AtanH1 : Rat := ((573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS001G039082F00AtanH2 : Rat := ((72861117943076946097098414944694271731404430955098114556751411870173 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G039082F00AtanH3 : Rat := ((2203811450465992473626253142982924564608961455 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G039082F00AtanH4 : Rat := ((51847774117297529320847 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F00AtanP1 : Rat := ((10917466029840892201 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G039082F00AtanP2 : Rat := ((119191064512729852918644179351702624401 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G039082F00AtanP3 : Rat := ((1301264397878302443871106727349961623118955946559033196601 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G039082F00AtanP4 : Rat := ((14206509859677729690765312422647025111122118699035815717698759568550880608801 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G039082F00AtanP5 : Rat := ((155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G039082F00AtanP6 : Rat := ((1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G039082F00AtanH6_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 6 0 = q11EdgeS001G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082F00AtanH5_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 5 1 = q11EdgeS001G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10917466029840892201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH6)) = q11EdgeS001G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 5 0 q11EdgeS001G039082F00AtanH6 q11EdgeS001G039082F00AtanH5 q11EdgeS001G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_367b653866c53120 : q11EdgeS001G039082F00AtanH4 = N3.frac (51847774117297529320847) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanH4_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 4 2 = q11EdgeS001G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH4 = N3.frac (51847774117297529320847) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_367b653866c53120
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10917466029840892201 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-10917466029840892201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH5) = N3.frac (-10917466029840892201) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-10917466029840892201 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51847774117297529320847 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH5)) = N3.frac (51847774117297529320847) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51847774117297529320847 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51847774117297529320847 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH5)) = q11EdgeS001G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 4 1 q11EdgeS001G039082F00AtanH5 q11EdgeS001G039082F00AtanH4 q11EdgeS001G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_59234610c1ed0581 : q11EdgeS001G039082F00AtanH3 = N3.frac (2203811450465992473626253142982924564608961455) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanH3_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 3 3 = q11EdgeS001G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH3 = N3.frac (2203811450465992473626253142982924564608961455) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_59234610c1ed0581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH4 = N3.frac (51847774117297529320847) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_367b653866c53120
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10917466029840892201 : Int) * (51847774117297529320847 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-566046312648459626540423715609032069014247 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH4) = N3.frac (-566046312648459626540423715609032069014247) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-566046312648459626540423715609032069014247 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2203811450465992473626253142982924564608961455 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH4)) = N3.frac (2203811450465992473626253142982924564608961455) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2203811450465992473626253142982924564608961455 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2203811450465992473626253142982924564608961455 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH4)) = q11EdgeS001G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 3 2 q11EdgeS001G039082F00AtanH4 q11EdgeS001G039082F00AtanH3 q11EdgeS001G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7596d955e8d5f69 : q11EdgeS001G039082F00AtanH2 = N3.frac (72861117943076946097098414944694271731404430955098114556751411870173) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanH2_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 2 4 = q11EdgeS001G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH2 = N3.frac (72861117943076946097098414944694271731404430955098114556751411870173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c7596d955e8d5f69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH3 = N3.frac (2203811450465992473626253142982924564608961455) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_59234610c1ed0581
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10917466029840892201 : Int) * (2203811450465992473626253142982924564608961455 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-24060036646636856911755648017867573117974031496483908497219112455 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH3) = N3.frac (-24060036646636856911755648017867573117974031496483908497219112455) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-24060036646636856911755648017867573117974031496483908497219112455 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72861117943076946097098414944694271731404430955098114556751411870173 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH3)) = N3.frac (72861117943076946097098414944694271731404430955098114556751411870173) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72861117943076946097098414944694271731404430955098114556751411870173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72861117943076946097098414944694271731404430955098114556751411870173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH3)) = q11EdgeS001G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 2 3 q11EdgeS001G039082F00AtanH3 q11EdgeS001G039082F00AtanH2 q11EdgeS001G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dada36bc59c43440 : q11EdgeS001G039082F00AtanH1 = N3.frac (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanH1_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 1 5 = q11EdgeS001G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH1 = N3.frac (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dada36bc59c43440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH2 = N3.frac (72861117943076946097098414944694271731404430955098114556751411870173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c7596d955e8d5f69
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10917466029840892201 : Int) * (72861117943076946097098414944694271731404430955098114556751411870173 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-795458780039773260582610646544393071274958146840672442802268917410977919990384300220773 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH2) = N3.frac (-795458780039773260582610646544393071274958146840672442802268917410977919990384300220773) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-795458780039773260582610646544393071274958146840672442802268917410977919990384300220773 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH2)) = N3.frac (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH2)) = q11EdgeS001G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 1 4 q11EdgeS001G039082F00AtanH2 q11EdgeS001G039082F00AtanH1 q11EdgeS001G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2fa447c49a7cb01d : q11EdgeS001G039082F00AtanH0 = N3.frac (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanH0_exact : hsum (-q11EdgeS001G039082F00AtanDown ^ 2) 0 6 = q11EdgeS001G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge8 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (-10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F00AtanH0 = N3.frac (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2fa447c49a7cb01d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F00AtanH1 = N3.frac (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dada36bc59c43440
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10917466029840892201 : Int) * (573612879273263798428883885963033677244751896024095941200933624394188241129485664440458907 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-6262399123745082323876885473301414633943417536871870641044599492439015486234156573462895336712255226757284307 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH1) = N3.frac (-6262399123745082323876885473301414633943417536871870641044599492439015486234156573462895336712255226757284307) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-6262399123745082323876885473301414633943417536871870641044599492439015486234156573462895336712255226757284307 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH1)) = N3.frac (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F00AtanDown ^ 2)) * q11EdgeS001G039082F00AtanH1)) = q11EdgeS001G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F00AtanDown ^ 2) 0 5 q11EdgeS001G039082F00AtanH1 q11EdgeS001G039082F00AtanH0 q11EdgeS001G039082F00AtanH1_exact hBridge33
theorem q11EdgeS001G039082F00AtanP0_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e20f9f551772457c : q11EdgeS001G039082F00AtanP1 = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP1_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP1 = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e20f9f551772457c
  have hBridge2 : q11EdgeS001G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP0 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10917466029840892201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (10917466029840892201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP0 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 0 q11EdgeS001G039082F00AtanP0 q11EdgeS001G039082F00AtanP1 q11EdgeS001G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32a2893d89b83c52 : q11EdgeS001G039082F00AtanP2 = N3.frac (119191064512729852918644179351702624401) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP2_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP2 = N3.frac (119191064512729852918644179351702624401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_32a2893d89b83c52
  have hBridge2 : q11EdgeS001G039082F00AtanP1 = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e20f9f551772457c
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10917466029840892201 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (119191064512729852918644179351702624401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP1 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (119191064512729852918644179351702624401) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119191064512729852918644179351702624401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (119191064512729852918644179351702624401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP1 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 1 q11EdgeS001G039082F00AtanP1 q11EdgeS001G039082F00AtanP2 q11EdgeS001G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7dd031bf9bb21241 : q11EdgeS001G039082F00AtanP3 = N3.frac (1301264397878302443871106727349961623118955946559033196601) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP3_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP3 = N3.frac (1301264397878302443871106727349961623118955946559033196601) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7dd031bf9bb21241
  have hBridge2 : q11EdgeS001G039082F00AtanP2 = N3.frac (119191064512729852918644179351702624401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_32a2893d89b83c52
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119191064512729852918644179351702624401 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1301264397878302443871106727349961623118955946559033196601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP2 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (1301264397878302443871106727349961623118955946559033196601) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1301264397878302443871106727349961623118955946559033196601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1301264397878302443871106727349961623118955946559033196601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP2 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 2 q11EdgeS001G039082F00AtanP2 q11EdgeS001G039082F00AtanP3 q11EdgeS001G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_264b1998c46ae3f2 : q11EdgeS001G039082F00AtanP4 = N3.frac (14206509859677729690765312422647025111122118699035815717698759568550880608801) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP4_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP4 = N3.frac (14206509859677729690765312422647025111122118699035815717698759568550880608801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_264b1998c46ae3f2
  have hBridge2 : q11EdgeS001G039082F00AtanP3 = N3.frac (1301264397878302443871106727349961623118955946559033196601) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7dd031bf9bb21241
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1301264397878302443871106727349961623118955946559033196601 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (14206509859677729690765312422647025111122118699035815717698759568550880608801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP3 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (14206509859677729690765312422647025111122118699035815717698759568550880608801) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14206509859677729690765312422647025111122118699035815717698759568550880608801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (14206509859677729690765312422647025111122118699035815717698759568550880608801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP3 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 3 q11EdgeS001G039082F00AtanP3 q11EdgeS001G039082F00AtanP4 q11EdgeS001G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d45dd853170a43a : q11EdgeS001G039082F00AtanP5 = N3.frac (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP5_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP5 = N3.frac (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6d45dd853170a43a
  have hBridge2 : q11EdgeS001G039082F00AtanP4 = N3.frac (14206509859677729690765312422647025111122118699035815717698759568550880608801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_264b1998c46ae3f2
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14206509859677729690765312422647025111122118699035815717698759568550880608801 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP4 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP4 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 4 q11EdgeS001G039082F00AtanP4 q11EdgeS001G039082F00AtanP5 q11EdgeS001G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67268d1dd77c253a : q11EdgeS001G039082F00AtanP6 = N3.frac (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanP6_exact : (q11EdgeS001G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G039082F00AtanP6 = N3.frac (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_67268d1dd77c253a
  have hBridge2 : q11EdgeS001G039082F00AtanP5 = N3.frac (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6d45dd853170a43a
  have hBridge3 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3304158899 : Int) * (3304158899 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10917466029840892201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F00AtanDown ^ 2) = (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanDown) := pow_two q11EdgeS001G039082F00AtanDown
  have hBridge10 : (q11EdgeS001G039082F00AtanDown ^ 2) = N3.frac (10917466029840892201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155099088795631314131207580656171279846117980159022941124895945301779040393188316296851892861001 : Int) * (10917466029840892201 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F00AtanP5 * (q11EdgeS001G039082F00AtanDown ^ 2)) = N3.frac (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F00AtanP5 * (q11EdgeS001G039082F00AtanDown ^ 2)) = q11EdgeS001G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F00AtanDown ^ 2) 5 q11EdgeS001G039082F00AtanP5 q11EdgeS001G039082F00AtanP6 q11EdgeS001G039082F00AtanP5_exact hBridge19
def q11EdgeS001G039082F00AtanSeries : QI := ⟨((1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Rat) / (45045 * 2 ^ 468)), ((1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G039082F00AtanShifted : QI := ⟨((1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Rat) / (45045 * 2 ^ 468)), ((1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G039082F00AtanPositive : QI := ⟨((997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Rat) / (859165191650390625 * 2 ^ 468)), ((997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS001G039082F00AtanValue : QI := ⟨((1674282967449 : Rat) / 1099511627776), ((1674282967451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19808b52bc7cffa4 : q11EdgeS001G039082F00AtanSeries.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_813372418ae7751a : q11EdgeS001G039082F00AtanSeries.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanSeries_exact : atser q11EdgeS001G039082F00AtanRatio = q11EdgeS001G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082F00AtanRatio q11EdgeS001G039082F00AtanDown q11EdgeS001G039082F00AtanUp q11EdgeS001G039082F00AtanH0 q11EdgeS001G039082F00AtanP6 q11EdgeS001G039082F00AtanSeries
    q11EdgeS001G039082F00AtanDown_exact q11EdgeS001G039082F00AtanUp_exact q11EdgeS001G039082F00AtanH0_exact q11EdgeS001G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00AtanDown = N3.frac (3304158899) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G039082F00AtanUp = N3.frac (52866542385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082F00AtanH0 = N3.frac (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2fa447c49a7cb01d
  have hBridge7 : q11EdgeS001G039082F00AtanP6 = N3.frac (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_67268d1dd77c253a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3304158899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3304158899 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3304158899 : Int) * (8131437650187587052313173382401751385222796614430456481359718616866665256535884100028254134066511300778897407533 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (26867562073530964778237750366392676832669480531237464599516941888055963503837159361940962048509402372352659500508191586167 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) = N3.frac (26867562073530964778237750366392676832669480531237464599516941888055963503837159361940962048509402372352659500508191586167) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3304158899 : Int) * (1693289033185581009786539265485341022211298287655018067204313659964021994097640832662483648652669993993932317953201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) = N3.frac (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat)) = N3.frac (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((26867562073530964778237750366392676832669480531237464599516941888055963503837159361940962048509402372352659500508191586167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) - ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat))) = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((26867562073530964778237750366392676832669480531237464599516941888055963503837159361940962048509402372352659500508191586167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (5594896027579243811971599804466313092589217895498789788758913030757383291629445432147515211137708920765328020368766549685699 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1649420169962009844230700384695414790384511131892002649117533799390757132355141035601247042626231414466936688682833520456918335689357323524009051 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) + ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat))) = N3.frac (1649420169962009844230700384695414790384511131892002649117533799390757132355141035601247042626231414466936688682833520456918335689357323524009051) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52866542385 : Int) * 68719476736 - (3304158899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G039082F00AtanUp - q11EdgeS001G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1649420169962009844230700384695414790384511131892002649117533799390757132355141035601247042626231414466936688682833520456918335689357323524009051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) + ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F00AtanUp - q11EdgeS001G039082F00AtanDown)) = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082F00AtanSeries.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19808b52bc7cffa4
  have hBridge52 : q11EdgeS001G039082F00AtanSeries.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_813372418ae7751a
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) - ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat))) = q11EdgeS001G039082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanH0) + ((q11EdgeS001G039082F00AtanDown * q11EdgeS001G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F00AtanUp - q11EdgeS001G039082F00AtanDown)) = q11EdgeS001G039082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aae9d61ff1ce5f7f : q11EdgeS001G039082F00AtanShifted.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a1aff96df921f15 : q11EdgeS001G039082F00AtanShifted.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanShifted_exact : atanS q11EdgeS001G039082F00AtanReduced = q11EdgeS001G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082F00AtanReduced q11EdgeS001G039082F00AtanRatio q11EdgeS001G039082F00AtanIndex q11EdgeS001G039082F00AtanSeries q11EdgeS001G039082F00AtanShifted
    q11EdgeS001G039082F00AtanIndex_exact q11EdgeS001G039082F00AtanRatio_exact q11EdgeS001G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00AtanSeries.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19808b52bc7cffa4
  have hBridge5 : q11EdgeS001G039082F00AtanSeries.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_813372418ae7751a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082F00AtanSeries.lo) = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082F00AtanSeries.hi) = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082F00AtanShifted.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aae9d61ff1ce5f7f
  have hBridge17 : q11EdgeS001G039082F00AtanShifted.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a1aff96df921f15
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082F00AtanSeries.lo) = q11EdgeS001G039082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082F00AtanSeries.hi) = q11EdgeS001G039082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_72fbb9fc6bfe6e37 : q11EdgeS001G039082F00AtanPositive.lo = N3.frac (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce69489da7abaa51 : q11EdgeS001G039082F00AtanPositive.hi = N3.frac (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F00AtanPositive_exact : atanP q11EdgeS001G039082F00AtanMagnitude = q11EdgeS001G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082F00AtanMagnitude q11EdgeS001G039082F00AtanReduced q11EdgeS001G039082F00AtanShifted q11EdgeS001G039082F00AtanPositive
    q11EdgeS001G039082F00AtanReduced_exact q11EdgeS001G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00AtanMagnitude = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (1 : Int) * 233012915850000000000 < (4846173001769195606063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4613160085919195606062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082F00AtanShifted.lo = N3.frac (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aae9d61ff1ce5f7f
  have hBridge24 : q11EdgeS001G039082F00AtanShifted.hi = N3.frac (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a1aff96df921f15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1649420169993233570823618411032842207115692433247326226132609713797895695532337439803773144173690326247676930506682767231357441662616358758804571 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F00AtanShifted.hi) = N3.frac (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1649420169962009805458070913571255173421324486940452917474253783584143896255873732452580831634174569684656275498510699553195154533805134202114981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F00AtanShifted.lo) = N3.frac (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082F00AtanPositive.lo = N3.frac (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72fbb9fc6bfe6e37
  have hBridge46 : q11EdgeS001G039082F00AtanPositive.hi = N3.frac (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ce69489da7abaa51
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F00AtanShifted.hi) = q11EdgeS001G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F00AtanShifted.lo) = q11EdgeS001G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082F00AtanValue_exact : atanI q11EdgeS001G039082F00AtanArgument = q11EdgeS001G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082F00AtanArgument q11EdgeS001G039082F00AtanMagnitude q11EdgeS001G039082F00AtanPositive q11EdgeS001G039082F00AtanValue
    q11EdgeS001G039082F00AtanMagnitude_exact q11EdgeS001G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00AtanArgument = N3.frac (4846173001769195606063) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (0 : Int) * 233012915850000000000 ≤ (4846173001769195606063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4846173001769195606063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F00AtanPositive.lo = N3.frac (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72fbb9fc6bfe6e37
  have hBridge10 : q11EdgeS001G039082F00AtanPositive.hi = N3.frac (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ce69489da7abaa51
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674282967449 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 476659829388207652251323957776763036341135080083711048242031088545049749576550431425338504104962137101218910736966662520356657230693240435787819506099596296192 rfl
  have hInt13 : (997111389443011788865658153375212976267345380110850678248880125606278433174251913547492188373809887647076457317568304314456069001738195766859047243383782024017 : Int) * 1099511627776 < ((1674282967449 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178149177329704595444561860749540248658060421759493792265563431896788185084809757699227013483067459112472044978118537179964665376525703154612180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS001G039082F00AtanPositive.lo) = N3.frac (1674282967449) 1099511627776 := root129_rdn_cert (1674282967449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674282967451 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 476660646109032642815046921714722633405908620041998210741133514221094549210783519932968829966422691164380529302712175864154796643712791372710464283618725330943 rfl
  have hInt17 : (997111389443607334930744551494541425935359109937179576812287738136966468929151635938962095678256744374312075108758804538531464376489983317726712015294388460719 : Int) * 1099511627776 ≤ (1674282967451 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 178148360608879604880838896811580651593286881801206629766461006220743385450576669191596687621606905049310426412373023836166525963506152217689535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS001G039082F00AtanPositive.hi) = N3.frac (1674282967451) 1099511627776 := root129_rup_cert (1674282967451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082F00AtanValue.lo = N3.frac (1674282967449) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082F00AtanValue.hi = N3.frac (1674282967451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674282967449 : Int) * 1099511627776 = (1674282967449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082F00AtanPositive.lo) = q11EdgeS001G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674282967451 : Int) * 1099511627776 = (1674282967451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082F00AtanPositive.hi) = q11EdgeS001G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082F00 : EV := ⟨⟨((219800883535 : Rat) / 549755813888), ((13737555221 : Rat) / 34359738368)⟩, ⟨((2341515451823 : Rat) / 2199023255552), ((146344715739 : Rat) / 137438953472)⟩, ⟨((1674282967449 : Rat) / 1099511627776), ((1674282967451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082F00AtU_exact : edge q11EdgeS001G039082F00U q11EdgeS001G039082Y = q11EdgeS001G039082F00 := by
  refine q11Edge082_exact q11EdgeS001G039082F00U q11EdgeS001G039082Y q11EdgeS001G039082F00LogArgument q11EdgeS001G039082F00AtanArgument q11EdgeS001G039082F00LogValue q11EdgeS001G039082F00AtanValue q11EdgeS001G039082F00
    q11EdgeS001G039082F00LogArgument_exact q11EdgeS001G039082F00AtanArgument_exact q11EdgeS001G039082F00LogValue_exact q11EdgeS001G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F00U = N3.frac (14538519005307586818189) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (14538519005307586818189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14538519005307586818189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082F00LogValue.lo = N3.frac (2341515451823) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082F00LogValue.hi = N3.frac (146344715739) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2341515451823 : Int) * (2199023255552 : Int) = (2341515451823 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) = N3.frac (2341515451823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146344715739 : Int) * (137438953472 : Int) = (146344715739 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) = N3.frac (146344715739) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082F00AtanValue.lo = N3.frac (1674282967449) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082F00AtanValue.hi = N3.frac (1674282967451) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2341515451823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142492196271 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (142492196271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14538519005307586818189 : Int) * (142492196271 : Int) * (11036098108161516100797186703360000 : Int) = (2071625503593952351622759380773219 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (2071625503593952351622759380773219) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1674282967449 : Int) * (8621951647001184453747802112 : Int) = (1828732294702884966406171875 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.lo) = N3.frac (1828732294702884966406171875) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2071625503593952351622759380773219 : Int) * 8621951647001184453747802112 + (1828732294702884966406171875 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (4412402840813645108622659380773219 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.lo)) = N3.frac (4412402840813645108622659380773219) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146344715739 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8905762267 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (8905762267) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689756131760094756299824168960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14538519005307586818189 : Int) * (8905762267 : Int) * (689756131760094756299824168960000 : Int) = (129476593975530679414254185474463 : Int) * 5018636378809567805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (129476593975530679414254185474463) (689756131760094756299824168960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1674282967451 : Int) * (8621951647001184453747802112 : Int) = (1828732294705069462492265625 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.hi) = N3.frac (1828732294705069462492265625) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689756131760094756299824168960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689756131760094756299824168960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((129476593975530679414254185474463 : Int) * 8621951647001184453747802112 + (1828732294705069462492265625 : Int) * 689756131760094756299824168960000) * (689756131760094756299824168960000 : Int) = (275775177551936236413635435474463 : Int) * 689756131760094756299824168960000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.hi)) = N3.frac (275775177551936236413635435474463) (689756131760094756299824168960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (439601767070 : Int) * 11036098108161516100797186703360000 ≤ (4412402840813645108622659380773219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771074772981038630194313842130944 rfl
  have hInt80 : (4412402840813645108622659380773219 : Int) * 1099511627776 < ((439601767070 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10265023335180477470602872861229055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.lo))) = N3.frac (439601767070) 1099511627776 := root129_rdn_cert (439601767070 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689756131760094756299824168960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((439601767072 : Int)-1) * 689756131760094756299824168960000 < (275775177551936236413635435474463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549665767911647938951359693324287 rfl
  have hInt84 : (275775177551936236413635435474463 : Int) * 1099511627776 ≤ (439601767072 : Int) * 689756131760094756299824168960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140090363848446817348464475635712 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.hi))) = N3.frac (439601767072) 1099511627776 := root129_rup_cert (439601767072 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082F00.g.lo = N3.frac (219800883535) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (439601767070 : Int) * 549755813888 = (219800883535 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.lo))) = q11EdgeS001G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082F00.g.hi = N3.frac (13737555221) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (439601767072 : Int) * 34359738368 = (13737555221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F00AtanValue.hi))) = q11EdgeS001G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082F00.l.lo = N3.frac (2341515451823) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2341515451823 : Int) * 2199023255552 = (2341515451823 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.lo) = q11EdgeS001G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082F00.l.hi = N3.frac (146344715739) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146344715739 : Int) * 137438953472 = (146344715739 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F00LogValue.hi) = q11EdgeS001G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082F00.a.lo = N3.frac (1674282967449) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674282967449 : Int) * 1099511627776 = (1674282967449 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082F00AtanValue.lo = q11EdgeS001G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082F00.a.hi = N3.frac (1674282967451) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674282967451 : Int) * 1099511627776 = (1674282967451 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082F00AtanValue.hi = q11EdgeS001G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082F00_exact : edge (q11EdgeS001G039082X + frequencyEdge 0) q11EdgeS001G039082Y = q11EdgeS001G039082F00 := by
  rw [q11EdgeS001G039082F00U_exact]
  exact q11EdgeS001G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
