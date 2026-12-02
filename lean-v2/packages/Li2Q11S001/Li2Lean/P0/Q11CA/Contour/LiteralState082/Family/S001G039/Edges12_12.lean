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
def q11EdgeS001G039082F03U : Rat := ((29594428141736290233189 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082F03LogArgument : Rat := ((876318832206969165306608610850787511997109721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082F03AtanArgument : Rat := ((9864809380578763411063 : Rat) / 233012915850000000000)
theorem q11EdgeS001G039082F03U_exact : q11EdgeS001G039082X + frequencyEdge 3 = q11EdgeS001G039082F03U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 2 + (7 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (29594428141736290233189 : Int) * 5018636378809567805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G039082X + frequencyEdge 3) = N3.frac (29594428141736290233189) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082F03U = N3.frac (29594428141736290233189) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29594428141736290233189 : Int) * 5018636378809567805000 = (29594428141736290233189 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X + frequencyEdge 3) = q11EdgeS001G039082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082F03LogArgument_exact : q11EdgeS001G039082F03U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082F03LogArgument := by
  have hBridge1 : q11EdgeS001G039082F03U = N3.frac (29594428141736290233189) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29594428141736290233189 : Int) * (29594428141736290233189 : Int) * (25186711102710811757916620610892518025000000 : Int) = (875830177036392892675606110850787511997109721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082F03U * q11EdgeS001G039082F03U) = N3.frac (875830177036392892675606110850787511997109721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03U ^ 2) = (q11EdgeS001G039082F03U * q11EdgeS001G039082F03U) := pow_two q11EdgeS001G039082F03U
  have hBridge8 : (q11EdgeS001G039082F03U ^ 2) = N3.frac (875830177036392892675606110850787511997109721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((875830177036392892675606110850787511997109721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082F03U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082F03LogArgument = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 = (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082F03U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082F03AtanArgument_exact : q11EdgeS001G039082F03U / q11EdgeS001G039082Y = q11EdgeS001G039082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G039082F03U = N3.frac (29594428141736290233189) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29594428141736290233189 : Int) * 1003727275761913561 * (233012915850000000000 : Int) = (9864809380578763411063 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082F03U / q11EdgeS001G039082Y) = N3.frac (9864809380578763411063) (233012915850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082F03AtanArgument = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hInt10 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9864809380578763411063 : Int) * 233012915850000000000 = (9864809380578763411063 : Int) * 233012915850000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082F03U / q11EdgeS001G039082Y) = q11EdgeS001G039082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082F03LogK : Int := 5
def q11EdgeS001G039082F03LogDown : Rat := ((1195475093147 : Rat) / 1099511627776)
def q11EdgeS001G039082F03LogUp : Rat := ((298868773287 : Rat) / 274877906944)
def q11EdgeS001G039082F03LogY : Rat := ((95963465371 : Rat) / 2294986720923)
theorem q11EdgeS001G039082F03LogK_exact : logRed q11EdgeS001G039082F03LogArgument = q11EdgeS001G039082F03LogK := by
  have hBridge1 : q11EdgeS001G039082F03LogArgument = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1059929693790020661760284833832697048680681 : Int) * 876318832206969165306608610850787511997109721 + (-36878032534529366137590541679872723633294730 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082F03LogArgument.num = (876318832206969165306608610850787511997109721 : Int) ∧ q11EdgeS001G039082F03LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (1059929693790020661760284833832697048680681) (-36878032534529366137590541679872723633294730) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 876318832206969165306608610850787511997109721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (876318832206969165306608610850787511997109721 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 876318832206969165306608610850787511997109721 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (876318832206969165306608610850787511997109721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082F03LogArgument / pow2z (5 : Int)) = N3.frac (876318832206969165306608610850787511997109721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (805974755286745976253331859548560576800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805974755286745976253331859548560576799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (876318832206969165306608610850787511997109721 : Int) * 3 ≤ (4 : Int) * 805974755286745976253331859548560576800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594942524526076409093501605641879771208670837 rfl
  have hBridge42 : (q11EdgeS001G039082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (805974755286745976253331859548560576800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805974755286745976253331859548560576799999999 rfl
  have hInt45 : (2 : Int) * 805974755286745976253331859548560576800000000 ≤ (876318832206969165306608610850787511997109721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017006986047415543413162113455241382391329163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G039082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 876318832206969165306608610850787511997109721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G039082F03LogDown_exact : rdn (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK) = q11EdgeS001G039082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogArgument = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805974755286745976253331859548560576800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876318832206969165306608610850787511997109721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK) = N3.frac (876318832206969165306608610850787511997109721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805974755286745976253331859548560576800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195475093147 : Int) * 805974755286745976253331859548560576800000000 ≤ (876318832206969165306608610850787511997109721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94904821729904983769336647683190754383210496 rfl
  have hInt18 : (876318832206969165306608610850787511997109721 : Int) * 1099511627776 < ((1195475093147 : Int)+1) * 805974755286745976253331859548560576800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711069933556840992483995211865369822416789503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK)) = N3.frac (1195475093147) 1099511627776 := root129_rdn_cert (1195475093147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F03LogDown = N3.frac (1195475093147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195475093147 : Int) * 1099511627776 = (1195475093147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK)) = q11EdgeS001G039082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F03LogUp_exact : rup (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK) = q11EdgeS001G039082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G039082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G039082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogArgument = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805974755286745976253331859548560576800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876318832206969165306608610850787511997109721 : Int) * 1 * (805974755286745976253331859548560576800000000 : Int) = (876318832206969165306608610850787511997109721 : Int) * 25186711102710811757916620610892518025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK) = N3.frac (876318832206969165306608610850787511997109721) (805974755286745976253331859548560576800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805974755286745976253331859548560576800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195475093148 : Int)-1) * 805974755286745976253331859548560576800000000 < (876318832206969165306608610850787511997109721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94904821729904983769336647683190754383210495 rfl
  have hInt18 : (876318832206969165306608610850787511997109721 : Int) * 1099511627776 ≤ (1195475093148 : Int) * 805974755286745976253331859548560576800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711069933556840992483995211865369822416789504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK)) = N3.frac (1195475093148) 1099511627776 := root129_rup_cert (1195475093148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082F03LogUp = N3.frac (298868773287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195475093148 : Int) * 274877906944 = (298868773287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082F03LogArgument / pow2z q11EdgeS001G039082F03LogK)) = q11EdgeS001G039082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082F03LogY_exact : logCoordinate q11EdgeS001G039082F03LogDown = q11EdgeS001G039082F03LogY := by
  have hBridge1 : q11EdgeS001G039082F03LogDown = N3.frac (1195475093147) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195475093147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95963465371 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082F03LogDown - (1 : Rat)) = N3.frac (95963465371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195475093147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294986720923 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082F03LogDown + (1 : Rat)) = N3.frac (2294986720923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95963465371 : Int) * 1099511627776 * (2294986720923 : Int) = (95963465371 : Int) * 1099511627776 * (2294986720923 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082F03LogDown - (1 : Rat)) / (q11EdgeS001G039082F03LogDown + (1 : Rat))) = N3.frac (95963465371) (2294986720923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082F03LogDown = ((q11EdgeS001G039082F03LogDown - (1 : Rat)) / (q11EdgeS001G039082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082F03LogDown = N3.frac (95963465371) (2294986720923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt23 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95963465371 : Int) * 2294986720923 = (95963465371 : Int) * 2294986720923 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082F03LogDown = q11EdgeS001G039082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082F03LogH0 : Rat := ((1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228 : Rat) / 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865)
def q11EdgeS001G039082F03LogH1 : Rat := ((98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843 : Rat) / 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185)
def q11EdgeS001G039082F03LogH2 : Rat := ((11264568792742021444684627085198314944702842372602630494906611493506180210528 : Rat) / 56252495229660832930057236533540699664729659375539437099014279829276446264265)
def q11EdgeS001G039082F03LogH3 : Rat := ((305565580439538819463385020041402645354849753160135 : Rat) / 2136050092768991524329698262770770241244539150540157)
def q11EdgeS001G039082F03LogH4 : Rat := ((6446609491279560310133332 : Rat) / 57936604541341942745691219)
def q11EdgeS001G039082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F03LogP1 : Rat := ((9208986686011116167641 : Rat) / 5266964049212903885971929)
def q11EdgeS001G039082F03LogP2 : Rat := ((84805435783129999875610749624635022815504881 : Rat) / 27740910295701188627658418997022990146032975981041)
def q11EdgeS001G039082F03LogP3 : Rat := ((780972129028214863702714382610057020957379804234071378071249755721 : Rat) / 146110377219898267350798016970235583544752362014388148309127999556562198089)
def q11EdgeS001G039082F03LogP4 : Rat := ((7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161 : Rat) / 769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681)
def q11EdgeS001G039082F03LogP5 : Rat := ((66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201 : Rat) / 4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649)
def q11EdgeS001G039082F03LogP6 : Rat := ((609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841 : Rat) / 21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921)
theorem q11EdgeS001G039082F03LogH6_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 6 0 = q11EdgeS001G039082F03LogH6 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082F03LogH5_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 5 1 = q11EdgeS001G039082F03LogH5 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5266964049212903885971929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH6)) = q11EdgeS001G039082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 5 0 q11EdgeS001G039082F03LogH6 q11EdgeS001G039082F03LogH5 q11EdgeS001G039082F03LogH6_exact hBridge32
theorem q11EdgeS001G039082F03LogH4_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 4 2 = q11EdgeS001G039082F03LogH4 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH4 = N3.frac (6446609491279560310133332) (57936604541341942745691219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (1 : Int) * (57936604541341942745691219 : Int) = (9208986686011116167641 : Int) * 5266964049212903885971929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH5) = N3.frac (9208986686011116167641) (57936604541341942745691219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57936604541341942745691219 + (9208986686011116167641 : Int) * 9) * (57936604541341942745691219 : Int) = (6446609491279560310133332 : Int) * 9 * 57936604541341942745691219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH5)) = N3.frac (6446609491279560310133332) (57936604541341942745691219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6446609491279560310133332 : Int) * 57936604541341942745691219 = (6446609491279560310133332 : Int) * 57936604541341942745691219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH5)) = q11EdgeS001G039082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 4 1 q11EdgeS001G039082F03LogH5 q11EdgeS001G039082F03LogH4 q11EdgeS001G039082F03LogH5_exact hBridge32
theorem q11EdgeS001G039082F03LogH3_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 3 3 = q11EdgeS001G039082F03LogH3 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH3 = N3.frac (305565580439538819463385020041402645354849753160135) (2136050092768991524329698262770770241244539150540157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH4 = N3.frac (6446609491279560310133332) (57936604541341942745691219) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57936604541341942745691219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305150013252713074904242608967252891606362735791451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (6446609491279560310133332 : Int) * (305150013252713074904242608967252891606362735791451 : Int) = (59366740975106365591773010592821964069573909812 : Int) * 5266964049212903885971929 * 57936604541341942745691219 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH4) = N3.frac (59366740975106365591773010592821964069573909812) (305150013252713074904242608967252891606362735791451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305150013252713074904242608967252891606362735791451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2136050092768991524329698262770770241244539150540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305150013252713074904242608967252891606362735791451 + (59366740975106365591773010592821964069573909812 : Int) * 7) * (2136050092768991524329698262770770241244539150540157 : Int) = (305565580439538819463385020041402645354849753160135 : Int) * 7 * 305150013252713074904242608967252891606362735791451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH4)) = N3.frac (305565580439538819463385020041402645354849753160135) (2136050092768991524329698262770770241244539150540157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2136050092768991524329698262770770241244539150540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2136050092768991524329698262770770241244539150540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305565580439538819463385020041402645354849753160135 : Int) * 2136050092768991524329698262770770241244539150540157 = (305565580439538819463385020041402645354849753160135 : Int) * 2136050092768991524329698262770770241244539150540157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH4)) = q11EdgeS001G039082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 3 2 q11EdgeS001G039082F03LogH4 q11EdgeS001G039082F03LogH3 q11EdgeS001G039082F03LogH4_exact hBridge32
theorem q11EdgeS001G039082F03LogH2_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 2 4 = q11EdgeS001G039082F03LogH2 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH2 = N3.frac (11264568792742021444684627085198314944702842372602630494906611493506180210528) (56252495229660832930057236533540699664729659375539437099014279829276446264265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH3 = N3.frac (305565580439538819463385020041402645354849753160135) (2136050092768991524329698262770770241244539150540157) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2136050092768991524329698262770770241244539150540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11250499045932166586011447306708139932945931875107887419802855965855289252853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (305565580439538819463385020041402645354849753160135 : Int) * (11250499045932166586011447306708139932945931875107887419802855965855289252853 : Int) = (2813949361970971734635955698035002351382099498948615020751105530178191535 : Int) * 5266964049212903885971929 * 2136050092768991524329698262770770241244539150540157 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH3) = N3.frac (2813949361970971734635955698035002351382099498948615020751105530178191535) (11250499045932166586011447306708139932945931875107887419802855965855289252853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11250499045932166586011447306708139932945931875107887419802855965855289252853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56252495229660832930057236533540699664729659375539437099014279829276446264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11250499045932166586011447306708139932945931875107887419802855965855289252853 + (2813949361970971734635955698035002351382099498948615020751105530178191535 : Int) * 5) * (56252495229660832930057236533540699664729659375539437099014279829276446264265 : Int) = (11264568792742021444684627085198314944702842372602630494906611493506180210528 : Int) * 5 * 11250499045932166586011447306708139932945931875107887419802855965855289252853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH3)) = N3.frac (11264568792742021444684627085198314944702842372602630494906611493506180210528) (56252495229660832930057236533540699664729659375539437099014279829276446264265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56252495229660832930057236533540699664729659375539437099014279829276446264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56252495229660832930057236533540699664729659375539437099014279829276446264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11264568792742021444684627085198314944702842372602630494906611493506180210528 : Int) * 56252495229660832930057236533540699664729659375539437099014279829276446264265 = (11264568792742021444684627085198314944702842372602630494906611493506180210528 : Int) * 56252495229660832930057236533540699664729659375539437099014279829276446264265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH3)) = q11EdgeS001G039082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 2 3 q11EdgeS001G039082F03LogH3 q11EdgeS001G039082F03LogH2 q11EdgeS001G039082F03LogH3_exact hBridge32
theorem q11EdgeS001G039082F03LogH1_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 1 5 = q11EdgeS001G039082F03LogH1 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH1 = N3.frac (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843) (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH2 = N3.frac (11264568792742021444684627085198314944702842372602630494906611493506180210528) (56252495229660832930057236533540699664729659375539437099014279829276446264265) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56252495229660832930057236533540699664729659375539437099014279829276446264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (11264568792742021444684627085198314944702842372602630494906611493506180210528 : Int) * (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) = (103735264036017587751930913590910601318457935294310307836915625083131949707470101112297785921124448 : Int) * 5266964049212903885971929 * 56252495229660832930057236533540699664729659375539437099014279829276446264265 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH2) = N3.frac (103735264036017587751930913590910601318457935294310307836915625083131949707470101112297785921124448) (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 + (103735264036017587751930913590910601318457935294310307836915625083131949707470101112297785921124448 : Int) * 3) * (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) = (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843 : Int) * 3 * 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH2)) = N3.frac (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843) (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843 : Int) * 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 = (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843 : Int) * 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH2)) = q11EdgeS001G039082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 1 4 q11EdgeS001G039082F03LogH2 q11EdgeS001G039082F03LogH1 q11EdgeS001G039082F03LogH2_exact hBridge32
theorem q11EdgeS001G039082F03LogH0_exact : hsum (q11EdgeS001G039082F03LogY ^ 2) 0 6 = q11EdgeS001G039082F03LogH0 := by
  have hBridge1 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt2 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge6 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge8 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082F03LogH0 = N3.frac (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228) (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082F03LogH1 = N3.frac (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843) (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185) := rfl
  have hInt19 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9208986686011116167641 : Int) * (98863691948417344366424926358145040745208396883970585581978621769992078470608153613722158556156396843 : Int) * (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) = (910434422882879708415191041375297354292789865078605521547307768471529016869371093039331452173616857333426049317921311157363 : Int) * 5266964049212903885971929 * 296279870053143980336018986333662390431669816846028825822425118434726839562702050537829582310705817185 := rfl
  have hBridge23 : ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH1) = N3.frac (910434422882879708415191041375297354292789865078605521547307768471529016869371093039331452173616857333426049317921311157363) (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 + (910434422882879708415191041375297354292789865078605521547307768471529016869371093039331452173616857333426049317921311157363 : Int) * 1) * (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) = (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228 : Int) * 1 * 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH1)) = N3.frac (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228) (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228 : Int) * 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 = (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228 : Int) * 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082F03LogY ^ 2) * q11EdgeS001G039082F03LogH1)) = q11EdgeS001G039082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 0 5 q11EdgeS001G039082F03LogH1 q11EdgeS001G039082F03LogH0 q11EdgeS001G039082F03LogH1_exact hBridge32
theorem q11EdgeS001G039082F03LogP0_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F03LogP0 := by
  have hBridge1 : q11EdgeS001G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082F03LogP1_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F03LogP1 := by
  have hBridge1 : q11EdgeS001G039082F03LogP1 = N3.frac (9208986686011116167641) (5266964049212903885971929) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9208986686011116167641 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 1 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP0 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9208986686011116167641 : Int) * 5266964049212903885971929 = (9208986686011116167641 : Int) * 5266964049212903885971929 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP0 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 0 q11EdgeS001G039082F03LogP0 q11EdgeS001G039082F03LogP1 q11EdgeS001G039082F03LogP0_exact hBridge19
theorem q11EdgeS001G039082F03LogP2_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F03LogP2 := by
  have hBridge1 : q11EdgeS001G039082F03LogP2 = N3.frac (84805435783129999875610749624635022815504881) (27740910295701188627658418997022990146032975981041) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP1 = N3.frac (9208986686011116167641) (5266964049212903885971929) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27740910295701188627658418997022990146032975981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9208986686011116167641 : Int) * (9208986686011116167641 : Int) * (27740910295701188627658418997022990146032975981041 : Int) = (84805435783129999875610749624635022815504881 : Int) * 5266964049212903885971929 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP1 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (84805435783129999875610749624635022815504881) (27740910295701188627658418997022990146032975981041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27740910295701188627658418997022990146032975981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27740910295701188627658418997022990146032975981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84805435783129999875610749624635022815504881 : Int) * 27740910295701188627658418997022990146032975981041 = (84805435783129999875610749624635022815504881 : Int) * 27740910295701188627658418997022990146032975981041 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP1 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 1 q11EdgeS001G039082F03LogP1 q11EdgeS001G039082F03LogP2 q11EdgeS001G039082F03LogP1_exact hBridge19
theorem q11EdgeS001G039082F03LogP3_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F03LogP3 := by
  have hBridge1 : q11EdgeS001G039082F03LogP3 = N3.frac (780972129028214863702714382610057020957379804234071378071249755721) (146110377219898267350798016970235583544752362014388148309127999556562198089) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP2 = N3.frac (84805435783129999875610749624635022815504881) (27740910295701188627658418997022990146032975981041) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (27740910295701188627658418997022990146032975981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146110377219898267350798016970235583544752362014388148309127999556562198089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84805435783129999875610749624635022815504881 : Int) * (9208986686011116167641 : Int) * (146110377219898267350798016970235583544752362014388148309127999556562198089 : Int) = (780972129028214863702714382610057020957379804234071378071249755721 : Int) * 27740910295701188627658418997022990146032975981041 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP2 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (780972129028214863702714382610057020957379804234071378071249755721) (146110377219898267350798016970235583544752362014388148309127999556562198089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146110377219898267350798016970235583544752362014388148309127999556562198089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146110377219898267350798016970235583544752362014388148309127999556562198089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (780972129028214863702714382610057020957379804234071378071249755721 : Int) * 146110377219898267350798016970235583544752362014388148309127999556562198089 = (780972129028214863702714382610057020957379804234071378071249755721 : Int) * 146110377219898267350798016970235583544752362014388148309127999556562198089 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP2 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 2 q11EdgeS001G039082F03LogP2 q11EdgeS001G039082F03LogP3 q11EdgeS001G039082F03LogP2_exact hBridge19
theorem q11EdgeS001G039082F03LogP4_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F03LogP4 := by
  have hBridge1 : q11EdgeS001G039082F03LogP4 = N3.frac (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161) (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP3 = N3.frac (780972129028214863702714382610057020957379804234071378071249755721) (146110377219898267350798016970235583544752362014388148309127999556562198089) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (146110377219898267350798016970235583544752362014388148309127999556562198089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (780972129028214863702714382610057020957379804234071378071249755721 : Int) * (9208986686011116167641 : Int) * (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 : Int) = (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161 : Int) * 146110377219898267350798016970235583544752362014388148309127999556562198089 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP3 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161) (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161 : Int) * 769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 = (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161 : Int) * 769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP3 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 3 q11EdgeS001G039082F03LogP3 q11EdgeS001G039082F03LogP4 q11EdgeS001G039082F03LogP3_exact hBridge19
theorem q11EdgeS001G039082F03LogP5_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F03LogP5 := by
  have hBridge1 : q11EdgeS001G039082F03LogP5 = N3.frac (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201) (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP4 = N3.frac (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161) (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7191961938366586215294827730360612374761168799614381032451785058858041234132974934824161 : Int) * (9208986686011116167641 : Int) * (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 : Int) = (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201 : Int) * 769558104034140208664984380087434780341999524275399547590714593336952830032992339059297616391443681 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP4 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201) (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201 : Int) * 4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 = (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201 : Int) * 4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP4 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 4 q11EdgeS001G039082F03LogP4 q11EdgeS001G039082F03LogP5 q11EdgeS001G039082F03LogP4_exact hBridge19
theorem q11EdgeS001G039082F03LogP6_exact : (q11EdgeS001G039082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F03LogP6 := by
  have hBridge1 : q11EdgeS001G039082F03LogP6 = N3.frac (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841) (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921) := rfl
  have hBridge2 : q11EdgeS001G039082F03LogP5 = N3.frac (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201) (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649) := rfl
  have hBridge3 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hInt4 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge8 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge10 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge9.trans hBridge8
  have hInt11 : (4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66230681736716592098495772415636574361273350017988701131693034739668612793133539966746929080782002422533174201 : Int) * (9208986686011116167641 : Int) * (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 : Int) = (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841 : Int) * 4053234867728260258493889476622354161546004527106565918280561958564155832730506149280898999027224898045766482445320150430649 * 5266964049212903885971929 := rfl
  have hBridge15 : (q11EdgeS001G039082F03LogP5 * (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841) (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841 : Int) * 21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 = (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841 : Int) * 21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 := rfl
  have hBridge19 : (q11EdgeS001G039082F03LogP5 * (q11EdgeS001G039082F03LogY ^ 2)) = q11EdgeS001G039082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03LogY ^ 2) 5 q11EdgeS001G039082F03LogP5 q11EdgeS001G039082F03LogP6 q11EdgeS001G039082F03LogP5_exact hBridge19
def q11EdgeS001G039082F03LogPositive : QI := ⟨((975655345565 : Rat) / 274877906944), ((1951310691131 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082F03LogPositive_exact : logPos q11EdgeS001G039082F03LogArgument q11EdgeS001G039082F03LogK = q11EdgeS001G039082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082F03LogArgument q11EdgeS001G039082F03LogK q11EdgeS001G039082F03LogDown q11EdgeS001G039082F03LogUp q11EdgeS001G039082F03LogY q11EdgeS001G039082F03LogH0 q11EdgeS001G039082F03LogP6 q11EdgeS001G039082F03LogPositive
    q11EdgeS001G039082F03LogDown_exact q11EdgeS001G039082F03LogUp_exact q11EdgeS001G039082F03LogY_exact q11EdgeS001G039082F03LogH0_exact q11EdgeS001G039082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03LogDown = N3.frac (1195475093147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082F03LogUp = N3.frac (298868773287) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082F03LogY = N3.frac (95963465371) (2294986720923) := rfl
  have hBridge7 : q11EdgeS001G039082F03LogH0 = N3.frac (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228) (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865) := rfl
  have hBridge8 : q11EdgeS001G039082F03LogP6 = N3.frac (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841) (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195475093147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195475093146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294986720923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294986720922 rfl
  have hInt15 : (0 : Int) * 2294986720923 ≤ (95963465371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95963465371 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G039082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95963465371 : Int) * (1561405858498263079228562639540981649549504532801106484059563661815671524618114238566185446077655202604953521790766179226957228 : Int) * (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) = (149837917032074595067198000253695347861890335983666515713533500962018149337801179731968169746237252812058446281432684147804089498876151588 : Int) * 2294986720923 * 1560495424075380199520147448499606352195211742936027878538016354047199995601244867473146114625481585747620095741448257915799865 := rfl
  have hBridge21 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0) = N3.frac (149837917032074595067198000253695347861890335983666515713533500962018149337801179731968169746237252812058446281432684147804089498876151588) (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (149837917032074595067198000253695347861890335983666515713533500962018149337801179731968169746237252812058446281432684147804089498876151588 : Int) * (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) = (299675834064149190134396000507390695723780671967333031427067001924036298675602359463936339492474505624116892562865368295608178997752303176 : Int) * 1 * 3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) = N3.frac (299675834064149190134396000507390695723780671967333031427067001924036298675602359463936339492474505624116892562865368295608178997752303176) (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48993932665473785665975369070105211517272155374988560122095992877324953239944036125121684945325934457230057778912492784624650792446822211757751623040860546643083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95963465371 : Int) * (609917466318862685351503427465556366497717234012606686277219922323967477456374234866415742320277811206611658380632234766302172229841 : Int) * (48993932665473785665975369070105211517272155374988560122095992877324953239944036125121684945325934457230057778912492784624650792446822211757751623040860546643083 : Int) = (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 2294986720923 * 21348242331340966536899027004630078901719567487824678711358214058311118098375259496194958561824700974594684704476895100461616882349868163659275251921 := rfl
  have hBridge31 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) = N3.frac (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011) (48993932665473785665975369070105211517272155374988560122095992877324953239944036125121684945325934457230057778912492784624650792446822211757751623040860546643083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294986720923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95963465371 : Int) * (95963465371 : Int) * (5266964049212903885971929 : Int) = (9208986686011116167641 : Int) * 2294986720923 * 2294986720923 := rfl
  have hBridge36 : (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) = N3.frac (9208986686011116167641) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G039082F03LogY ^ 2) = (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogY) := pow_two q11EdgeS001G039082F03LogY
  have hBridge38 : (q11EdgeS001G039082F03LogY ^ 2) = N3.frac (9208986686011116167641) (5266964049212903885971929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5266964049212903885971929 - (9208986686011116167641 : Int) * 1) * (5266964049212903885971929 : Int) = (5257755062526892769804288 : Int) * 1 * 5266964049212903885971929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2)) = N3.frac (5257755062526892769804288) (5266964049212903885971929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48993932665473785665975369070105211517272155374988560122095992877324953239944036125121684945325934457230057778912492784624650792446822211757751623040860546643083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5266964049212903885971929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48908269564416716878348747834020247767742869770788729330676839793025267514894012294025530221838601532827271832462653443681200603618742133414454830703426746187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5257755062526892769804288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 5266964049212903885971929 * (48908269564416716878348747834020247767742869770788729330676839793025267514894012294025530221838601532827271832462653443681200603618742133414454830703426746187776 : Int) = (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 48993932665473785665975369070105211517272155374988560122095992877324953239944036125121684945325934457230057778912492784624650792446822211757751623040860546643083 * (5257755062526892769804288 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))) = N3.frac (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011) (48908269564416716878348747834020247767742869770788729330676839793025267514894012294025530221838601532827271832462653443681200603618742133414454830703426746187776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48908269564416716878348747834020247767742869770788729330676839793025267514894012294025530221838601532827271832462653443681200603618742133414454830703426746187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * (24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 : Int) = (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 1 * 48908269564416716878348747834020247767742869770788729330676839793025267514894012294025530221838601532827271832462653443681200603618742133414454830703426746187776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2)))) = N3.frac (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011) (24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G039082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G039082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G039082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G039082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298868773287 : Int) * 1099511627776 - (1195475093147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195475093147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195475093147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195475093147 : Int) = (1 : Int) * 1099511627776 * (1195475093147 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) / q11EdgeS001G039082F03LogDown) = N3.frac (1) (1195475093147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((299675834064149190134396000507390695723780671967333031427067001924036298675602359463936339492474505624116892562865368295608178997752303176 : Int) * 24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 - (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395) * (3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960 : Int) = (262603688944624903722974947128041739694437450855535528789508966912485292146776098212093992489475684627210559406380321267789884534834617904875156875491225563681703 : Int) * 3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 * 24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) = N3.frac (262603688944624903722974947128041739694437450855535528789508966912485292146776098212093992489475684627210559406380321267789884534834617904875156875491225563681703) (3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G039082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((262603688944624903722974947128041739694437450855535528789508966912485292146776098212093992489475684627210559406380321267789884534834617904875156875491225563681703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960) * (59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000 : Int) = (212460623602397030529500673968115008816786016746011091901961837999168773066375447348539660534915579482793111252968512798599926061295576020059769687023018833088602608375156508107 : Int) * 3138280630383405999694044652682965898430167476958943465385097220052454665539032455533304855901310265023083275916353595969543705398869286894094184970136549547048960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogK : Rat) * L2.lo)) = N3.frac (212460623602397030529500673968115008816786016746011091901961837999168773066375447348539660534915579482793111252968512798599926061295576020059769687023018833088602608375156508107) (59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((299675834064149190134396000507390695723780671967333031427067001924036298675602359463936339492474505624116892562865368295608178997752303176 : Int) * 24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 + (58529793658258238149833068124378728671652272336718685116007054922087362866214992050819907899041238926825353605254683398082380782500424656336011 : Int) * 3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395) * (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) = (787811066833874756236865958242968594454774808338227663540776600010843415765760584643551384453970933012960760480894937458891929650610070238058673151800662069773579 : Int) * 3581316276314103113271264690905576598480790460702418229524474279571731337874480982258979302362791876694648894976805653853252310409076075395 * 24454134782208358439174373917010123883871434885394364665338419896512633757447006147012765110919300766413635916231326721840600301809371066707227415351713373093888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) = N3.frac (787811066833874756236865958242968594454774808338227663540776600010843415765760584643551384453970933012960760480894937458891929650610070238058673151800662069773579) (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195475093147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((787811066833874756236865958242968594454774808338227663540776600010843415765760584643551384453970933012960760480894937458891929650610070238058673151800662069773579 : Int) * 1195475093147 + (1 : Int) * 9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880) * (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) = (787811066841750154013967563258045389551862296396850597717004777666611397160885703098473226103520384433627172839375824028941424159076049146957705280004210374116619 : Int) * 9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 * 1195475093147 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) / q11EdgeS001G039082F03LogDown)) = N3.frac (787811066841750154013967563258045389551862296396850597717004777666611397160885703098473226103520384433627172839375824028941424159076049146957705280004210374116619) (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G039082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((787811066841750154013967563258045389551862296396850597717004777666611397160885703098473226103520384433627172839375824028941424159076049146957705280004210374116619 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880) * (179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000 : Int) = (637381870807341303740832743403400340713968138846212148764680115229721049894876270839773684146444790232608518242600654709751614191831168889873587591848200271133234178094678208159 : Int) * 9414841891150217999082133958048897695290502430876830396155291660157363996617097366599914567703930795069249827749060787908631116196607860682282554910409648641146880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) / q11EdgeS001G039082F03LogDown)) + ((q11EdgeS001G039082F03LogK : Rat) * L2.hi)) = N3.frac (637381870807341303740832743403400340713968138846212148764680115229721049894876270839773684146444790232608518242600654709751614191831168889873587591848200271133234178094678208159) (179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902621382260 : Int) * 59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000 ≤ (212460623602397030529500673968115008816786016746011091901961837999168773066375447348539660534915579482793111252968512798599926061295576020059769687023018833088602608375156508107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48759336032585275330359416747140057949117102324106671579134101943241541656095016099923829482263631588982640332169013424877392311713962394644139486502000975767782707487710380032 rfl
  have hInt114 : (212460623602397030529500673968115008816786016746011091901961837999168773066375447348539660534915579482793111252968512798599926061295576020059769687023018833088602608375156508107 : Int) * 1099511627776 < ((3902621382260 : Int)+1) * 59857952697437400812035458615931814163783406771830434138967461014794438658505105124155137174631314564191499250723907393828271968819986093408473681833964339200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11098616664852125481676041868791756214666304447723762559833359071552897002410089024231307692367682975208858918554893968950879657106023698764334195331963363432217292512289619967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogK : Rat) * L2.lo))) = N3.frac (3902621382260) 1099511627776 := root129_rdn_cert (3902621382260 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902621382262 : Int)-1) * 179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000 < (637381870807341303740832743403400340713968138846212148764680115229721049894876270839773684146444790232608518242600654709751614191831168889873587591848200271133234178094678208159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131864158126331691273799306638784019110348070505352865593733839634818522489899558514815509288668708186992892899171586451949165455954112714613083571490454534677118895817054224383 rfl
  have hInt118 : (637381870807341303740832743403400340713968138846212148764680115229721049894876270839773684146444790232608518242600654709751614191831168889873587591848200271133234178094678208159 : Int) * 1099511627776 ≤ (3902621382262 : Int) * 179573858092312202436106375847795442491350220315491302416902383044383315975515315372465411523893943692574497752171722181484815906459958280225421045501893017600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47709699965980511162307069209011423381002149810138436823168543409564793485615756857649902235225235505581604853000135729535650450505845565612337474011438482922881104182945775616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) / q11EdgeS001G039082F03LogDown)) + ((q11EdgeS001G039082F03LogK : Rat) * L2.hi))) = N3.frac (3902621382262) 1099511627776 := root129_rup_cert (3902621382262 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G039082F03LogPositive.lo = N3.frac (975655345565) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G039082F03LogPositive.hi = N3.frac (1951310691131) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902621382260 : Int) * 274877906944 = (975655345565 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogK : Rat) * L2.lo))) = q11EdgeS001G039082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902621382262 : Int) * 549755813888 = (1951310691131 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G039082F03LogY * q11EdgeS001G039082F03LogP6) / ((1 : Rat) - (q11EdgeS001G039082F03LogY ^ 2))))) + ((q11EdgeS001G039082F03LogUp - q11EdgeS001G039082F03LogDown) / q11EdgeS001G039082F03LogDown)) + ((q11EdgeS001G039082F03LogK : Rat) * L2.hi))) = q11EdgeS001G039082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G039082F03LogValue : QI := ⟨((975655345565 : Rat) / 274877906944), ((1951310691131 : Rat) / 549755813888)⟩
theorem q11EdgeS001G039082F03LogValue_exact : logI q11EdgeS001G039082F03LogArgument = q11EdgeS001G039082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082F03LogArgument q11EdgeS001G039082F03LogK q11EdgeS001G039082F03LogPositive q11EdgeS001G039082F03LogValue q11EdgeS001G039082F03LogK_exact q11EdgeS001G039082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03LogArgument = N3.frac (876318832206969165306608610850787511997109721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (876318832206969165306608610850787511997109721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876318832206969165306608610850787511997109720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F03LogPositive.lo = N3.frac (975655345565) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G039082F03LogPositive.hi = N3.frac (1951310691131) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G039082F03LogValue.lo = N3.frac (975655345565) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G039082F03LogValue.hi = N3.frac (1951310691131) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975655345565 : Int) * 274877906944 = (975655345565 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G039082F03LogPositive.lo = q11EdgeS001G039082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951310691131 : Int) * 549755813888 = (1951310691131 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G039082F03LogPositive.hi = q11EdgeS001G039082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082F03AtanMagnitude : Rat := ((9864809380578763411063 : Rat) / 233012915850000000000)
def q11EdgeS001G039082F03AtanReduced : Rat := ((233012915850000000000 : Rat) / 9864809380578763411063)
def q11EdgeS001G039082F03AtanRatio : Rat := ((233012915850000000000 : Rat) / 9864809380578763411063)
def q11EdgeS001G039082F03AtanDown : Rat := ((25971146579 : Rat) / 1099511627776)
def q11EdgeS001G039082F03AtanUp : Rat := ((6492786645 : Rat) / 274877906944)
def q11EdgeS001G039082F03AtanIndex : Nat := 0
theorem q11EdgeS001G039082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082F03AtanArgument = q11EdgeS001G039082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082F03AtanArgument = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (0 : Int) * 233012915850000000000 ≤ (9864809380578763411063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9864809380578763411063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082F03AtanMagnitude = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9864809380578763411063 : Int) * 233012915850000000000 = (9864809380578763411063 : Int) * 233012915850000000000 := rfl
  have hBridge11 : q11EdgeS001G039082F03AtanArgument = q11EdgeS001G039082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082F03AtanMagnitude = q11EdgeS001G039082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G039082F03AtanMagnitude = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (1 : Int) * 233012915850000000000 < (9864809380578763411063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9631796464728763411062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 233012915850000000000 * (9864809380578763411063 : Int) = (233012915850000000000 : Int) * 1 * (9864809380578763411063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082F03AtanMagnitude) = N3.frac (233012915850000000000) (9864809380578763411063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082F03AtanReduced = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hInt14 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (233012915850000000000 : Int) * 9864809380578763411063 = (233012915850000000000 : Int) * 9864809380578763411063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082F03AtanMagnitude) = q11EdgeS001G039082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082F03AtanIndex_exact : atIdx q11EdgeS001G039082F03AtanReduced = q11EdgeS001G039082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G039082F03AtanReduced = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9864809380578763411063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9864809380578763411062 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (233012915850000000000 : Int) * 8 < (1 : Int) * 9864809380578763411063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8000706053778763411062 rfl
  have hBridge13 : q11EdgeS001G039082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082F03AtanIndex]
theorem q11EdgeS001G039082F03AtanRatio_exact : (q11EdgeS001G039082F03AtanReduced - (q11EdgeS001G039082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082F03AtanReduced * ((q11EdgeS001G039082F03AtanIndex : Rat) / 4)) = q11EdgeS001G039082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G039082F03AtanReduced = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((233012915850000000000 : Int) * 1 - (0 : Int) * 9864809380578763411063) * (9864809380578763411063 : Int) = (233012915850000000000 : Int) * 9864809380578763411063 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082F03AtanReduced - ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (233012915850000000000) (9864809380578763411063) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233012915850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9864809380578763411063 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082F03AtanReduced * ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082F03AtanReduced * ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (233012915850000000000 : Int) * 1 * (9864809380578763411063 : Int) = (233012915850000000000 : Int) * 9864809380578763411063 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F03AtanReduced - ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F03AtanReduced * ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (233012915850000000000) (9864809380578763411063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082F03AtanRatio = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hInt35 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9864809380578763411063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (233012915850000000000 : Int) * 9864809380578763411063 = (233012915850000000000 : Int) * 9864809380578763411063 := rfl
  have hBridge38 : ((q11EdgeS001G039082F03AtanReduced - ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082F03AtanReduced * ((q11EdgeS001G039082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082F03AtanDown_exact : rdn q11EdgeS001G039082F03AtanRatio = q11EdgeS001G039082F03AtanDown := by
  have hBridge1 : q11EdgeS001G039082F03AtanRatio = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hInt2 : 0 < (9864809380578763411063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25971146579 : Int) * 9864809380578763411063 ≤ (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2160350246320796796523 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 < ((25971146579 : Int)+1) * 9864809380578763411063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7704459134257966614539 rfl
  have hBridge5 : (rdn q11EdgeS001G039082F03AtanRatio) = N3.frac (25971146579) 1099511627776 := root129_rdn_cert (25971146579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25971146579 : Int) * 1099511627776 = (25971146579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082F03AtanRatio) = q11EdgeS001G039082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082F03AtanUp_exact : rup q11EdgeS001G039082F03AtanRatio = q11EdgeS001G039082F03AtanUp := by
  have hBridge1 : q11EdgeS001G039082F03AtanRatio = N3.frac (233012915850000000000) (9864809380578763411063) := rfl
  have hInt2 : 0 < (9864809380578763411063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25971146580 : Int)-1) * 9864809380578763411063 < (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2160350246320796796522 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 ≤ (25971146580 : Int) * 9864809380578763411063 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7704459134257966614540 rfl
  have hBridge5 : (rup q11EdgeS001G039082F03AtanRatio) = N3.frac (25971146580) 1099511627776 := root129_rup_cert (25971146580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082F03AtanUp = N3.frac (6492786645) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25971146580 : Int) * 274877906944 = (6492786645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082F03AtanRatio) = q11EdgeS001G039082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082F03AtanH0 : Rat := ((1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G039082F03AtanH1 : Rat := ((352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G039082F03AtanH2 : Rat := ((174848180671950425112938947886820844112698717812817579653568099694415443899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G039082F03AtanH3 : Rat := ((144625903339513282561589297655801663444488001947695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082F03AtanH4 : Rat := ((13292113511669269791138767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082F03AtanP1 : Rat := ((674500454627903403241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082F03AtanP2 : Rat := ((454950863293248377502661826629629849304081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082F03AtanP3 : Rat := ((306864564124653161129570389481977484684636321778924435369926521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082F03AtanP4 : Rat := ((206980288011271973922366176552556621553560779532794721360096116558491749320003254561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082F03AtanP5 : Rat := ((139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082F03AtanP6 : Rat := ((94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082F03AtanH6_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 6 0 = q11EdgeS001G039082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082F03AtanH5_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 5 1 = q11EdgeS001G039082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-674500454627903403241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH6)) = q11EdgeS001G039082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 5 0 q11EdgeS001G039082F03AtanH6 q11EdgeS001G039082F03AtanH5 q11EdgeS001G039082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc34e2d4a80f0973 : q11EdgeS001G039082F03AtanH4 = N3.frac (13292113511669269791138767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanH4_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 4 2 = q11EdgeS001G039082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH4 = N3.frac (13292113511669269791138767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc34e2d4a80f0973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-674500454627903403241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-674500454627903403241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH5) = N3.frac (-674500454627903403241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-674500454627903403241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292113511669269791138767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH5)) = N3.frac (13292113511669269791138767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292113511669269791138767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292113511669269791138767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH5)) = q11EdgeS001G039082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 4 1 q11EdgeS001G039082F03AtanH5 q11EdgeS001G039082F03AtanH4 q11EdgeS001G039082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f5d6087d23b7d17 : q11EdgeS001G039082F03AtanH3 = N3.frac (144625903339513282561589297655801663444488001947695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanH3_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 3 3 = q11EdgeS001G039082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH3 = N3.frac (144625903339513282561589297655801663444488001947695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f5d6087d23b7d17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH4 = N3.frac (13292113511669269791138767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc34e2d4a80f0973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-674500454627903403241 : Int) * (13292113511669269791138767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8965536606586620082214397587193643064188543847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH4) = N3.frac (-8965536606586620082214397587193643064188543847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8965536606586620082214397587193643064188543847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144625903339513282561589297655801663444488001947695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH4)) = N3.frac (144625903339513282561589297655801663444488001947695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144625903339513282561589297655801663444488001947695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144625903339513282561589297655801663444488001947695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH4)) = q11EdgeS001G039082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 3 2 q11EdgeS001G039082F03AtanH4 q11EdgeS001G039082F03AtanH3 q11EdgeS001G039082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c06e6e6bc3c600c4 : q11EdgeS001G039082F03AtanH2 = N3.frac (174848180671950425112938947886820844112698717812817579653568099694415443899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanH2_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 2 4 = q11EdgeS001G039082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH2 = N3.frac (174848180671950425112938947886820844112698717812817579653568099694415443899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06e6e6bc3c600c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH3 = N3.frac (144625903339513282561589297655801663444488001947695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f5d6087d23b7d17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-674500454627903403241 : Int) * (144625903339513282561589297655801663444488001947695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-13935748221924703161500937345617790844437595573739440094182846710782785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH3) = N3.frac (-13935748221924703161500937345617790844437595573739440094182846710782785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-13935748221924703161500937345617790844437595573739440094182846710782785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174848180671950425112938947886820844112698717812817579653568099694415443899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH3)) = N3.frac (174848180671950425112938947886820844112698717812817579653568099694415443899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174848180671950425112938947886820844112698717812817579653568099694415443899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174848180671950425112938947886820844112698717812817579653568099694415443899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH3)) = q11EdgeS001G039082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 2 3 q11EdgeS001G039082F03AtanH3 q11EdgeS001G039082F03AtanH2 q11EdgeS001G039082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec5009fdb7b3fb01 : q11EdgeS001G039082F03AtanH1 = N3.frac (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanH1_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 1 5 = q11EdgeS001G039082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH1 = N3.frac (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec5009fdb7b3fb01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH2 = N3.frac (174848180671950425112938947886820844112698717812817579653568099694415443899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06e6e6bc3c600c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-674500454627903403241 : Int) * (174848180671950425112938947886820844112698717812817579653568099694415443899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-117935177354092354498585231741594077132271265640383208355078112239388485761363659492291810276659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH2) = N3.frac (-117935177354092354498585231741594077132271265640383208355078112239388485761363659492291810276659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-117935177354092354498585231741594077132271265640383208355078112239388485761363659492291810276659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH2)) = N3.frac (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH2)) = q11EdgeS001G039082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 1 4 q11EdgeS001G039082F03AtanH2 q11EdgeS001G039082F03AtanH1 q11EdgeS001G039082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83958299558ac84c : q11EdgeS001G039082F03AtanH0 = N3.frac (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanH0_exact : hsum (-q11EdgeS001G039082F03AtanDown ^ 2) 0 6 = q11EdgeS001G039082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge8 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (-674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082F03AtanH0 = N3.frac (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83958299558ac84c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082F03AtanH1 = N3.frac (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec5009fdb7b3fb01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-674500454627903403241 : Int) * (352319925749596071240679996286234504832313974923207323832906787178426866268044327094296452534258381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-237639950092571720776242801876889542331018856701460359944746858357228440398454717543559275952899255804619230571926812821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH1) = N3.frac (-237639950092571720776242801876889542331018856701460359944746858357228440398454717543559275952899255804619230571926812821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-237639950092571720776242801876889542331018856701460359944746858357228440398454717543559275952899255804619230571926812821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH1)) = N3.frac (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082F03AtanDown ^ 2)) * q11EdgeS001G039082F03AtanH1)) = q11EdgeS001G039082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082F03AtanDown ^ 2) 0 5 q11EdgeS001G039082F03AtanH1 q11EdgeS001G039082F03AtanH0 q11EdgeS001G039082F03AtanH1_exact hBridge33
theorem q11EdgeS001G039082F03AtanP0_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d28175e17b0450a : q11EdgeS001G039082F03AtanP1 = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP1_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP1 = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d28175e17b0450a
  have hBridge2 : q11EdgeS001G039082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP0 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674500454627903403241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (674500454627903403241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP0 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 0 q11EdgeS001G039082F03AtanP0 q11EdgeS001G039082F03AtanP1 q11EdgeS001G039082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_814cc5e31029f7f8 : q11EdgeS001G039082F03AtanP2 = N3.frac (454950863293248377502661826629629849304081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP2_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP2 = N3.frac (454950863293248377502661826629629849304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_814cc5e31029f7f8
  have hBridge2 : q11EdgeS001G039082F03AtanP1 = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d28175e17b0450a
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674500454627903403241 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (454950863293248377502661826629629849304081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP1 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (454950863293248377502661826629629849304081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (454950863293248377502661826629629849304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (454950863293248377502661826629629849304081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP1 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 1 q11EdgeS001G039082F03AtanP1 q11EdgeS001G039082F03AtanP2 q11EdgeS001G039082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c3a86000e275fb13 : q11EdgeS001G039082F03AtanP3 = N3.frac (306864564124653161129570389481977484684636321778924435369926521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP3_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP3 = N3.frac (306864564124653161129570389481977484684636321778924435369926521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3a86000e275fb13
  have hBridge2 : q11EdgeS001G039082F03AtanP2 = N3.frac (454950863293248377502661826629629849304081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_814cc5e31029f7f8
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (454950863293248377502661826629629849304081 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (306864564124653161129570389481977484684636321778924435369926521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP2 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (306864564124653161129570389481977484684636321778924435369926521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306864564124653161129570389481977484684636321778924435369926521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (306864564124653161129570389481977484684636321778924435369926521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP2 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 2 q11EdgeS001G039082F03AtanP2 q11EdgeS001G039082F03AtanP3 q11EdgeS001G039082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2029f5ebdee03535 : q11EdgeS001G039082F03AtanP4 = N3.frac (206980288011271973922366176552556621553560779532794721360096116558491749320003254561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP4_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP4 = N3.frac (206980288011271973922366176552556621553560779532794721360096116558491749320003254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2029f5ebdee03535
  have hBridge2 : q11EdgeS001G039082F03AtanP3 = N3.frac (306864564124653161129570389481977484684636321778924435369926521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3a86000e275fb13
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306864564124653161129570389481977484684636321778924435369926521 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (206980288011271973922366176552556621553560779532794721360096116558491749320003254561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP3 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (206980288011271973922366176552556621553560779532794721360096116558491749320003254561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206980288011271973922366176552556621553560779532794721360096116558491749320003254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (206980288011271973922366176552556621553560779532794721360096116558491749320003254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP3 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 3 q11EdgeS001G039082F03AtanP3 q11EdgeS001G039082F03AtanP4 q11EdgeS001G039082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34f557bfd7f4d4eb : q11EdgeS001G039082F03AtanP5 = N3.frac (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP5_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP5 = N3.frac (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34f557bfd7f4d4eb
  have hBridge2 : q11EdgeS001G039082F03AtanP4 = N3.frac (206980288011271973922366176552556621553560779532794721360096116558491749320003254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2029f5ebdee03535
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206980288011271973922366176552556621553560779532794721360096116558491749320003254561 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP4 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP4 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 4 q11EdgeS001G039082F03AtanP4 q11EdgeS001G039082F03AtanP5 q11EdgeS001G039082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_343342bb5d0f2a5b : q11EdgeS001G039082F03AtanP6 = N3.frac (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanP6_exact : (q11EdgeS001G039082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G039082F03AtanP6 = N3.frac (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_343342bb5d0f2a5b
  have hBridge2 : q11EdgeS001G039082F03AtanP5 = N3.frac (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34f557bfd7f4d4eb
  have hBridge3 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25971146579 : Int) * (25971146579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (674500454627903403241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082F03AtanDown ^ 2) = (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanDown) := pow_two q11EdgeS001G039082F03AtanDown
  have hBridge10 : (q11EdgeS001G039082F03AtanDown ^ 2) = N3.frac (674500454627903403241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139608298362617330774192171034041121883322290684294053476571031612184270313541168518921561790047955432201 : Int) * (674500454627903403241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082F03AtanP5 * (q11EdgeS001G039082F03AtanDown ^ 2)) = N3.frac (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082F03AtanP5 * (q11EdgeS001G039082F03AtanDown ^ 2)) = q11EdgeS001G039082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082F03AtanDown ^ 2) 5 q11EdgeS001G039082F03AtanP5 q11EdgeS001G039082F03AtanP6 q11EdgeS001G039082F03AtanP5_exact hBridge19
def q11EdgeS001G039082F03AtanSeries : QI := ⟨((521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Rat) / (6435 * 2 ^ 520)), ((521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082F03AtanShifted : QI := ⟨((521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Rat) / (6435 * 2 ^ 520)), ((521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082F03AtanPositive : QI := ⟨((651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Rat) / (122737884521484375 * 2 ^ 520)), ((651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G039082F03AtanValue : QI := ⟨((1701142508041 : Rat) / 1099511627776), ((1701142508043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ac8bedecc3813854 : q11EdgeS001G039082F03AtanSeries.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e41cdb6981cd1d94 : q11EdgeS001G039082F03AtanSeries.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanSeries_exact : atser q11EdgeS001G039082F03AtanRatio = q11EdgeS001G039082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082F03AtanRatio q11EdgeS001G039082F03AtanDown q11EdgeS001G039082F03AtanUp q11EdgeS001G039082F03AtanH0 q11EdgeS001G039082F03AtanP6 q11EdgeS001G039082F03AtanSeries
    q11EdgeS001G039082F03AtanDown_exact q11EdgeS001G039082F03AtanUp_exact q11EdgeS001G039082F03AtanH0_exact q11EdgeS001G039082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03AtanDown = N3.frac (25971146579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082F03AtanUp = N3.frac (6492786645) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082F03AtanH0 = N3.frac (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83958299558ac84c
  have hBridge7 : q11EdgeS001G039082F03AtanP6 = N3.frac (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_343342bb5d0f2a5b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25971146579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25971146579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (25971146579 : Int) * (1277976049702927180158903747339613988250873348593764178491231634629263344457937936624130890597715327304967450895938082408299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (33190503311286111201270029734109496182142215561093213004955295849198370641708873452150115788195077687952270702042392813934114655059121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) = N3.frac (33190503311286111201270029734109496182142215561093213004955295849198370641708873452150115788195077687952270702042392813934114655059121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25971146579 : Int) * (94165860715413371898033140730989051649782982586556055379751546071184440666506938725183886856967138771897319859726900939163441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) = N3.frac (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat)) = N3.frac (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((33190503311286111201270029734109496182142215561093213004955295849198370641708873452150115788195077687952270702042392813934114655059121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) - ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat))) = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((33190503311286111201270029734109496182142215561093213004955295849198370641708873452150115788195077687952270702042392813934114655059121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2445595371377698486140458139724251868040715614295251869067568911616602676693980161552322124291245168431179340014215063200426487849018339 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (521623133447242132614255344214420585421686900520372050548268251846568677416777910227870871367799337841788004561149081494383901407066832776999755668097353884653 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) + ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat))) = N3.frac (521623133447242132614255344214420585421686900520372050548268251846568677416777910227870871367799337841788004561149081494383901407066832776999755668097353884653) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6492786645 : Int) * 1099511627776 - (25971146579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082F03AtanUp - q11EdgeS001G039082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((521623133447242132614255344214420585421686900520372050548268251846568677416777910227870871367799337841788004561149081494383901407066832776999755668097353884653 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) + ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F03AtanUp - q11EdgeS001G039082F03AtanDown)) = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082F03AtanSeries.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac8bedecc3813854
  have hBridge52 : q11EdgeS001G039082F03AtanSeries.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41cdb6981cd1d94
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) - ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat))) = q11EdgeS001G039082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanH0) + ((q11EdgeS001G039082F03AtanDown * q11EdgeS001G039082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G039082F03AtanUp - q11EdgeS001G039082F03AtanDown)) = q11EdgeS001G039082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae85f56ced924d70 : q11EdgeS001G039082F03AtanShifted.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cd870d151591601 : q11EdgeS001G039082F03AtanShifted.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanShifted_exact : atanS q11EdgeS001G039082F03AtanReduced = q11EdgeS001G039082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082F03AtanReduced q11EdgeS001G039082F03AtanRatio q11EdgeS001G039082F03AtanIndex q11EdgeS001G039082F03AtanSeries q11EdgeS001G039082F03AtanShifted
    q11EdgeS001G039082F03AtanIndex_exact q11EdgeS001G039082F03AtanRatio_exact q11EdgeS001G039082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03AtanSeries.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac8bedecc3813854
  have hBridge5 : q11EdgeS001G039082F03AtanSeries.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41cdb6981cd1d94
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082F03AtanSeries.lo) = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082F03AtanSeries.hi) = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082F03AtanShifted.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae85f56ced924d70
  have hBridge17 : q11EdgeS001G039082F03AtanShifted.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd870d151591601
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082F03AtanSeries.lo) = q11EdgeS001G039082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082F03AtanSeries.hi) = q11EdgeS001G039082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2c3e987149fa4b81 : q11EdgeS001G039082F03AtanPositive.lo = N3.frac (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_811908c99ab7ffb3 : q11EdgeS001G039082F03AtanPositive.hi = N3.frac (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082F03AtanPositive_exact : atanP q11EdgeS001G039082F03AtanMagnitude = q11EdgeS001G039082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082F03AtanMagnitude q11EdgeS001G039082F03AtanReduced q11EdgeS001G039082F03AtanShifted q11EdgeS001G039082F03AtanPositive
    q11EdgeS001G039082F03AtanReduced_exact q11EdgeS001G039082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03AtanMagnitude = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (1 : Int) * 233012915850000000000 < (9864809380578763411063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9631796464728763411062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082F03AtanShifted.lo = N3.frac (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae85f56ced924d70
  have hBridge24 : q11EdgeS001G039082F03AtanShifted.hi = N3.frac (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd870d151591601
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (521623133467330584535538754223361163595405925697864279596317341202347352451967177367176063133273507615001575395562567796150153025399040500495975784043331167213 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F03AtanShifted.hi) = N3.frac (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (521623133447242132611834204796756663920407846962045041198907943388416378066401017005370434717872297481851205658100748777637033860452759864431333445126825729043 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F03AtanShifted.lo) = N3.frac (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082F03AtanPositive.lo = N3.frac (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3e987149fa4b81
  have hBridge46 : q11EdgeS001G039082F03AtanPositive.hi = N3.frac (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_811908c99ab7ffb3
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082F03AtanShifted.hi) = q11EdgeS001G039082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082F03AtanShifted.lo) = q11EdgeS001G039082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082F03AtanValue_exact : atanI q11EdgeS001G039082F03AtanArgument = q11EdgeS001G039082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082F03AtanArgument q11EdgeS001G039082F03AtanMagnitude q11EdgeS001G039082F03AtanPositive q11EdgeS001G039082F03AtanValue
    q11EdgeS001G039082F03AtanMagnitude_exact q11EdgeS001G039082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03AtanArgument = N3.frac (9864809380578763411063) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (0 : Int) * 233012915850000000000 ≤ (9864809380578763411063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9864809380578763411063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082F03AtanPositive.lo = N3.frac (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3e987149fa4b81
  have hBridge10 : q11EdgeS001G039082F03AtanPositive.hi = N3.frac (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_811908c99ab7ffb3
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1701142508041 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356185465057526303981189609148684335178447886475982889486141750916571902370208308559441347676598511809740940605249874993657490526688541534154062229562778468587535535676850176 rfl
  have hInt13 : (651804341965677060254463697814293867870234156862340077717544476703410095714841589135543233218113098802348342261195346528925089228824198949629976047990466849549150281444406151 : Int) * 1099511627776 < ((1701142508041 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65099906178707154689507904833027675711833944849759548920357848157400517227073306654035513205745353215578175641967106145228770390766908551809319271189912731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G039082F03AtanPositive.lo) = N3.frac (1701142508041) 1099511627776 := root129_rdn_cert (1701142508041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1701142508043 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356185467424342099132354390062053256214717390532399662024278542509256894904314652301801228766062433947280124401940427478962009703503074916993418335402589283696921888300204031 rfl
  have hInt17 : (651804341966060217069690099749565239396280326292901928299290224044661209609479642862911646273119335868076950353629332604740487894718835655786455737032786089079804896467700857 : Int) * 1099511627776 ≤ (1701142508043 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65099903811891359538343123919658754675564440793342776382221056564715524692966962911675632116281431078038991845276553659924251213952375168969963165350101916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G039082F03AtanPositive.hi) = N3.frac (1701142508043) 1099511627776 := root129_rup_cert (1701142508043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082F03AtanValue.lo = N3.frac (1701142508041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082F03AtanValue.hi = N3.frac (1701142508043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701142508041 : Int) * 1099511627776 = (1701142508041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082F03AtanPositive.lo) = q11EdgeS001G039082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701142508043 : Int) * 1099511627776 = (1701142508043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082F03AtanPositive.hi) = q11EdgeS001G039082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082F03 : EV := ⟨⟨((657491116793 : Rat) / 137438953472), ((5259928934351 : Rat) / 1099511627776)⟩, ⟨((975655345565 : Rat) / 549755813888), ((1951310691131 : Rat) / 1099511627776)⟩, ⟨((1701142508041 : Rat) / 1099511627776), ((1701142508043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082F03AtU_exact : edge q11EdgeS001G039082F03U q11EdgeS001G039082Y = q11EdgeS001G039082F03 := by
  refine q11Edge082_exact q11EdgeS001G039082F03U q11EdgeS001G039082Y q11EdgeS001G039082F03LogArgument q11EdgeS001G039082F03AtanArgument q11EdgeS001G039082F03LogValue q11EdgeS001G039082F03AtanValue q11EdgeS001G039082F03
    q11EdgeS001G039082F03LogArgument_exact q11EdgeS001G039082F03AtanArgument_exact q11EdgeS001G039082F03LogValue_exact q11EdgeS001G039082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082F03U = N3.frac (29594428141736290233189) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (29594428141736290233189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29594428141736290233189 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082F03LogValue.lo = N3.frac (975655345565) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G039082F03LogValue.hi = N3.frac (1951310691131) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975655345565 : Int) * (549755813888 : Int) = (975655345565 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) = N3.frac (975655345565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951310691131 : Int) * (1099511627776 : Int) = (1951310691131 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) = N3.frac (1951310691131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082F03AtanValue.lo = N3.frac (1701142508041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082F03AtanValue.hi = N3.frac (1701142508043) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975655345565 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425899531677 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) - (1 : Rat)) = N3.frac (425899531677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29594428141736290233189 : Int) * (425899531677 : Int) * (2759024527040379025199296675840000 : Int) = (12604253085814115387950544222227953 : Int) * 5018636378809567805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) - (1 : Rat))) = N3.frac (12604253085814115387950544222227953) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1701142508041 : Int) * (8621951647001184453747802112 : Int) = (1858069575351635068827421875 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.lo) = N3.frac (1858069575351635068827421875) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12604253085814115387950544222227953 : Int) * 8621951647001184453747802112 + (1858069575351635068827421875 : Int) * 2759024527040379025199296675840000) * (2759024527040379025199296675840000 : Int) = (13198835349926638609975319222227953 : Int) * 2759024527040379025199296675840000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.lo)) = N3.frac (13198835349926638609975319222227953) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951310691131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851799063355 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) - (1 : Rat)) = N3.frac (851799063355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1103609810816151610079718670336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29594428141736290233189 : Int) * (851799063355 : Int) * (1103609810816151610079718670336000 : Int) = (5041701234331565040808564946937819 : Int) * 5018636378809567805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) - (1 : Rat))) = N3.frac (5041701234331565040808564946937819) (1103609810816151610079718670336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1701142508043 : Int) * (8621951647001184453747802112 : Int) = (1858069575353819564913515625 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.hi) = N3.frac (1858069575353819564913515625) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1103609810816151610079718670336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1103609810816151610079718670336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5041701234331565040808564946937819 : Int) * 8621951647001184453747802112 + (1858069575353819564913515625 : Int) * 1103609810816151610079718670336000) * (1103609810816151610079718670336000 : Int) = (5279534139976853945117494946937819 : Int) * 1103609810816151610079718670336000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.hi)) = N3.frac (5279534139976853945117494946937819) (1103609810816151610079718670336000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2759024527040379025199296675840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5259928934344 : Int) * 2759024527040379025199296675840000 ≤ (13198835349926638609975319222227953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789521963667142847686073309462528 rfl
  have hInt80 : (13198835349926638609975319222227953 : Int) * 1099511627776 < ((5259928934344 : Int)+1) * 2759024527040379025199296675840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969502563373236177513223366377471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.lo))) = N3.frac (5259928934344) 1099511627776 := root129_rdn_cert (5259928934344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1103609810816151610079718670336000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5259928934351 : Int)-1) * 1103609810816151610079718670336000 < (5279534139976853945117494946937819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509473984892892474820678903660543 rfl
  have hInt84 : (5279534139976853945117494946937819 : Int) * 1099511627776 ≤ (5259928934351 : Int) * 1103609810816151610079718670336000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594135825923259135259039766675456 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.hi))) = N3.frac (5259928934351) 1099511627776 := root129_rup_cert (5259928934351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082F03.g.lo = N3.frac (657491116793) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5259928934344 : Int) * 137438953472 = (657491116793 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.lo))) = q11EdgeS001G039082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082F03.g.hi = N3.frac (5259928934351) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5259928934351 : Int) * 1099511627776 = (5259928934351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082F03AtanValue.hi))) = q11EdgeS001G039082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082F03.l.lo = N3.frac (975655345565) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975655345565 : Int) * 549755813888 = (975655345565 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.lo) = q11EdgeS001G039082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082F03.l.hi = N3.frac (1951310691131) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951310691131 : Int) * 1099511627776 = (1951310691131 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082F03LogValue.hi) = q11EdgeS001G039082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082F03.a.lo = N3.frac (1701142508041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701142508041 : Int) * 1099511627776 = (1701142508041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082F03AtanValue.lo = q11EdgeS001G039082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082F03.a.hi = N3.frac (1701142508043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701142508043 : Int) * 1099511627776 = (1701142508043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082F03AtanValue.hi = q11EdgeS001G039082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082F03_exact : edge (q11EdgeS001G039082X + frequencyEdge 3) q11EdgeS001G039082Y = q11EdgeS001G039082F03 := by
  rw [q11EdgeS001G039082F03U_exact]
  exact q11EdgeS001G039082F03AtU_exact

end Li2Lean.P0.Q11Data
end
