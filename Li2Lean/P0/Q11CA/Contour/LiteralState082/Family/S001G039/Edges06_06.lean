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
def q11EdgeS001G039082P06U : Rat := ((7010564437093235110689 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082P06LogArgument : Rat := ((49636668897212661102563316720051190082054721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082P06AtanArgument : Rat := ((2336854812364411703563 : Rat) / 233012915850000000000)
theorem q11EdgeS001G039082P06U_exact : q11EdgeS001G039082X - pinnedEdge 6 = q11EdgeS001G039082P06U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (32 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (7010564437093235110689 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 6) = N3.frac (7010564437093235110689) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P06U = N3.frac (7010564437093235110689) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7010564437093235110689 : Int) * 5018636378809567805000 = (7010564437093235110689 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 6) = q11EdgeS001G039082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P06LogArgument_exact : q11EdgeS001G039082P06U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P06LogArgument := by
  have hBridge1 : q11EdgeS001G039082P06U = N3.frac (7010564437093235110689) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7010564437093235110689 : Int) * (7010564437093235110689 : Int) * (25186711102710811757916620610892518025000000 : Int) = (49148013726636388471560816720051190082054721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082P06U * q11EdgeS001G039082P06U) = N3.frac (49148013726636388471560816720051190082054721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06U ^ 2) = (q11EdgeS001G039082P06U * q11EdgeS001G039082P06U) := pow_two q11EdgeS001G039082P06U
  have hBridge8 : (q11EdgeS001G039082P06U ^ 2) = N3.frac (49148013726636388471560816720051190082054721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49148013726636388471560816720051190082054721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P06U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P06LogArgument = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 = (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P06U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P06AtanArgument_exact : q11EdgeS001G039082P06U / q11EdgeS001G039082Y = q11EdgeS001G039082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P06U = N3.frac (7010564437093235110689) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7010564437093235110689 : Int) * 1003727275761913561 * (233012915850000000000 : Int) = (2336854812364411703563 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P06U / q11EdgeS001G039082Y) = N3.frac (2336854812364411703563) (233012915850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P06AtanArgument = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hInt10 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2336854812364411703563 : Int) * 233012915850000000000 = (2336854812364411703563 : Int) * 233012915850000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P06U / q11EdgeS001G039082Y) = q11EdgeS001G039082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P06LogK : Int := 1
def q11EdgeS001G039082P06LogDown : Rat := ((270857588323 : Rat) / 274877906944)
def q11EdgeS001G039082P06LogUp : Rat := ((1083430353293 : Rat) / 1099511627776)
def q11EdgeS001G039082P06LogY : Rat := ((-4020318621 : Rat) / 545735495267)
theorem q11EdgeS001G039082P06LogK_exact : logRed q11EdgeS001G039082P06LogArgument = q11EdgeS001G039082P06LogK := by
  have hBridge1 : q11EdgeS001G039082P06LogArgument = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6076839523394536694932229590942277620535681 : Int) * 49636668897212661102563316720051190082054721 + (-11975921355280314562246857757773402703768127 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P06LogArgument.num = (49636668897212661102563316720051190082054721 : Int) ∧ q11EdgeS001G039082P06LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (6076839523394536694932229590942277620535681) (-11975921355280314562246857757773402703768127) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49636668897212661102563316720051190082054721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49636668897212661102563316720051190082054721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49636668897212661102563316720051190082054721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49636668897212661102563316720051190082054721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P06LogArgument / pow2z (1 : Int)) = N3.frac (49636668897212661102563316720051190082054721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50373422205421623515833241221785036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50373422205421623515833241221785036049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49636668897212661102563316720051190082054721 : Int) * 3 ≤ (4 : Int) * 50373422205421623515833241221785036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52583682130048510755643014726986573953835837 rfl
  have hBridge42 : (q11EdgeS001G039082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50373422205421623515833241221785036050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50373422205421623515833241221785036049999999 rfl
  have hInt45 : (2 : Int) * 50373422205421623515833241221785036050000000 ≤ (49636668897212661102563316720051190082054721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48163162280794736276023467716583498146164163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G039082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49636668897212661102563316720051190082054721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G039082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G039082P06LogDown_exact : rdn (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK) = q11EdgeS001G039082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogArgument = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49636668897212661102563316720051190082054721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK) = N3.frac (49636668897212661102563316720051190082054721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50373422205421623515833241221785036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083430353292 : Int) * 50373422205421623515833241221785036050000000 ≤ (49636668897212661102563316720051190082054721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5616474540607560292901970635517116815530496 rfl
  have hInt18 : (49636668897212661102563316720051190082054721 : Int) * 1099511627776 < ((1083430353292 : Int)+1) * 50373422205421623515833241221785036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44756947664814063222931270586267919234469503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK)) = N3.frac (1083430353292) 1099511627776 := root129_rdn_cert (1083430353292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P06LogDown = N3.frac (270857588323) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083430353292 : Int) * 274877906944 = (270857588323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK)) = q11EdgeS001G039082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P06LogUp_exact : rup (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK) = q11EdgeS001G039082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogArgument = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49636668897212661102563316720051190082054721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (49636668897212661102563316720051190082054721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK) = N3.frac (49636668897212661102563316720051190082054721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50373422205421623515833241221785036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083430353293 : Int)-1) * 50373422205421623515833241221785036050000000 < (49636668897212661102563316720051190082054721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5616474540607560292901970635517116815530495 rfl
  have hInt18 : (49636668897212661102563316720051190082054721 : Int) * 1099511627776 ≤ (1083430353293 : Int) * 50373422205421623515833241221785036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44756947664814063222931270586267919234469504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK)) = N3.frac (1083430353293) 1099511627776 := root129_rup_cert (1083430353293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P06LogUp = N3.frac (1083430353293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083430353293 : Int) * 1099511627776 = (1083430353293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P06LogArgument / pow2z q11EdgeS001G039082P06LogK)) = q11EdgeS001G039082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P06LogY_exact : logCoordinate q11EdgeS001G039082P06LogDown = q11EdgeS001G039082P06LogY := by
  have hBridge1 : q11EdgeS001G039082P06LogDown = N3.frac (270857588323) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270857588323 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4020318621 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P06LogDown - (1 : Rat)) = N3.frac (-4020318621) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270857588323 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545735495267 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P06LogDown + (1 : Rat)) = N3.frac (545735495267) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4020318621 : Int) * 274877906944 * (545735495267 : Int) = (-4020318621 : Int) * 274877906944 * (545735495267 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P06LogDown - (1 : Rat)) / (q11EdgeS001G039082P06LogDown + (1 : Rat))) = N3.frac (-4020318621) (545735495267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P06LogDown = ((q11EdgeS001G039082P06LogDown - (1 : Rat)) / (q11EdgeS001G039082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P06LogDown = N3.frac (-4020318621) (545735495267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt23 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4020318621 : Int) * 545735495267 = (-4020318621 : Int) * 545735495267 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P06LogDown = q11EdgeS001G039082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P06LogH0 : Rat := ((82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908 : Rat) / 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715)
def q11EdgeS001G039082P06LogH1 : Rat := ((275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419 : Rat) / 826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305)
def q11EdgeS001G039082P06LogH2 : Rat := ((184930304894582829761653690786052021414737304714960405236470451823154208 : Rat) / 924615681164075747315222838803302507101273150946087550461274654036519915)
def q11EdgeS001G039082P06LogH3 : Rat := ((88704803612313006985983948607998051441937748245 : Rat) / 620907415818282800120302600903543709167064030647)
def q11EdgeS001G039082P06LogH4 : Rat := ((297840455035802255226268 : Rat) / 2680445077148860014611601)
def q11EdgeS001G039082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P06LogP1 : Rat := ((16162961814359341641 : Rat) / 297827230794317779401289)
def q11EdgeS001G039082P06LogP2 : Rat := ((261241334612438221039455319962956572881 : Rat) / 88701059402611828588614657271934815595294861521)
def q11EdgeS001G039082P06LogP3 : Rat := ((4222433715673110345971471373279857582437579840244794637721 : Rat) / 26417590890402164209006366822951500202893518598459644298893561543900569)
def q11EdgeS001G039082P06LogP4 : Rat := ((68247034910087912088948923431011944302755867572372248861618569332720664640161 : Rat) / 7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441)
def q11EdgeS001G039082P06LogP5 : Rat := ((1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201 : Rat) / 2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449)
def q11EdgeS001G039082P06LogP6 : Rat := ((17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841 : Rat) / 697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761)
theorem q11EdgeS001G039082P06LogH6_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 6 0 = q11EdgeS001G039082P06LogH6 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P06LogH5_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 5 1 = q11EdgeS001G039082P06LogH5 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297827230794317779401289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH6)) = q11EdgeS001G039082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 5 0 q11EdgeS001G039082P06LogH6 q11EdgeS001G039082P06LogH5 q11EdgeS001G039082P06LogH6_exact hBridge32
theorem q11EdgeS001G039082P06LogH4_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 4 2 = q11EdgeS001G039082P06LogH4 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH4 = N3.frac (297840455035802255226268) (2680445077148860014611601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (1 : Int) * (297827230794317779401289 : Int) = (1469360164941758331 : Int) * 297827230794317779401289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH5) = N3.frac (1469360164941758331) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2680445077148860014611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297827230794317779401289 + (1469360164941758331 : Int) * 9) * (2680445077148860014611601 : Int) = (297840455035802255226268 : Int) * 9 * 297827230794317779401289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH5)) = N3.frac (297840455035802255226268) (2680445077148860014611601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2680445077148860014611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2680445077148860014611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297840455035802255226268 : Int) * 2680445077148860014611601 = (297840455035802255226268 : Int) * 2680445077148860014611601 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH5)) = q11EdgeS001G039082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 4 1 q11EdgeS001G039082P06LogH5 q11EdgeS001G039082P06LogH4 q11EdgeS001G039082P06LogH5_exact hBridge32
theorem q11EdgeS001G039082P06LogH3_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 3 3 = q11EdgeS001G039082P06LogH3 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH3 = N3.frac (88704803612313006985983948607998051441937748245) (620907415818282800120302600903543709167064030647) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH4 = N3.frac (297840455035802255226268) (2680445077148860014611601) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2680445077148860014611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (297840455035802255226268 : Int) * (88701059402611828588614657271934815595294861521 : Int) = (534887100168342481327333723319406663269532 : Int) * 297827230794317779401289 * 2680445077148860014611601 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH4) = N3.frac (534887100168342481327333723319406663269532) (88701059402611828588614657271934815595294861521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (620907415818282800120302600903543709167064030647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88701059402611828588614657271934815595294861521 + (534887100168342481327333723319406663269532 : Int) * 7) * (620907415818282800120302600903543709167064030647 : Int) = (88704803612313006985983948607998051441937748245 : Int) * 7 * 88701059402611828588614657271934815595294861521 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH4)) = N3.frac (88704803612313006985983948607998051441937748245) (620907415818282800120302600903543709167064030647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (620907415818282800120302600903543709167064030647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (620907415818282800120302600903543709167064030647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88704803612313006985983948607998051441937748245 : Int) * 620907415818282800120302600903543709167064030647 = (88704803612313006985983948607998051441937748245 : Int) * 620907415818282800120302600903543709167064030647 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH4)) = q11EdgeS001G039082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 3 2 q11EdgeS001G039082P06LogH4 q11EdgeS001G039082P06LogH3 q11EdgeS001G039082P06LogH4_exact hBridge32
theorem q11EdgeS001G039082P06LogH2_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 2 4 = q11EdgeS001G039082P06LogH2 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH2 = N3.frac (184930304894582829761653690786052021414737304714960405236470451823154208) (924615681164075747315222838803302507101273150946087550461274654036519915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH3 = N3.frac (88704803612313006985983948607998051441937748245) (620907415818282800120302600903543709167064030647) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (620907415818282800120302600903543709167064030647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184923136232815149463044567760660501420254630189217510092254930807303983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (88704803612313006985983948607998051441937748245 : Int) * (184923136232815149463044567760660501420254630189217510092254930807303983 : Int) = (1433732353536059721824605078303998896534905148579028843104203170045 : Int) * 297827230794317779401289 * 620907415818282800120302600903543709167064030647 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH3) = N3.frac (1433732353536059721824605078303998896534905148579028843104203170045) (184923136232815149463044567760660501420254630189217510092254930807303983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184923136232815149463044567760660501420254630189217510092254930807303983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (924615681164075747315222838803302507101273150946087550461274654036519915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184923136232815149463044567760660501420254630189217510092254930807303983 + (1433732353536059721824605078303998896534905148579028843104203170045 : Int) * 5) * (924615681164075747315222838803302507101273150946087550461274654036519915 : Int) = (184930304894582829761653690786052021414737304714960405236470451823154208 : Int) * 5 * 184923136232815149463044567760660501420254630189217510092254930807303983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH3)) = N3.frac (184930304894582829761653690786052021414737304714960405236470451823154208) (924615681164075747315222838803302507101273150946087550461274654036519915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (924615681164075747315222838803302507101273150946087550461274654036519915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (924615681164075747315222838803302507101273150946087550461274654036519915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184930304894582829761653690786052021414737304714960405236470451823154208 : Int) * 924615681164075747315222838803302507101273150946087550461274654036519915 = (184930304894582829761653690786052021414737304714960405236470451823154208 : Int) * 924615681164075747315222838803302507101273150946087550461274654036519915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH3)) = q11EdgeS001G039082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 2 3 q11EdgeS001G039082P06LogH3 q11EdgeS001G039082P06LogH2 q11EdgeS001G039082P06LogH3_exact hBridge32
theorem q11EdgeS001G039082P06LogH1_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 1 5 = q11EdgeS001G039082P06LogH1 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH1 = N3.frac (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419) (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH2 = N3.frac (184930304894582829761653690786052021414737304714960405236470451823154208) (924615681164075747315222838803302507101273150946087550461274654036519915) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (924615681164075747315222838803302507101273150946087550461274654036519915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (184930304894582829761653690786052021414737304714960405236470451823154208 : Int) * (275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435 : Int) = (2989021456328972732129121051724098742064675826235726029019228462224666430143556986898775328 : Int) * 297827230794317779401289 * 924615681164075747315222838803302507101273150946087550461274654036519915 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH2) = N3.frac (2989021456328972732129121051724098742064675826235726029019228462224666430143556986898775328) (275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435 + (2989021456328972732129121051724098742064675826235726029019228462224666430143556986898775328 : Int) * 3) * (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 : Int) = (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419 : Int) * 3 * 275375727870098529994931639187367911314720235085998611595357465772859680864621778415729825170435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH2)) = N3.frac (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419) (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419 : Int) * 826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 = (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419 : Int) * 826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH2)) = q11EdgeS001G039082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 1 4 q11EdgeS001G039082P06LogH2 q11EdgeS001G039082P06LogH1 q11EdgeS001G039082P06LogH2_exact hBridge32
theorem q11EdgeS001G039082P06LogH0_exact : hsum (q11EdgeS001G039082P06LogY ^ 2) 0 6 = q11EdgeS001G039082P06LogH0 := by
  have hBridge1 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt2 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge6 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge8 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P06LogH0 = N3.frac (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908) (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P06LogH1 = N3.frac (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419) (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305) := rfl
  have hInt19 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16162961814359341641 : Int) * (275384694934467516913128026550523083610946429113477318773444523458246354863912209086690521496419 : Int) * (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) = (1483677436161598298824774464472680473877670966811309823830338754949130906450685147418543086491837639332578326361193 : Int) * 297827230794317779401289 * 826127183610295589984794917562103733944160705257995834786072397318579042593865335247189475511305 := rfl
  have hBridge23 : ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH1) = N3.frac (1483677436161598298824774464472680473877670966811309823830338754949130906450685147418543086491837639332578326361193) (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 + (1483677436161598298824774464472680473877670966811309823830338754949130906450685147418543086491837639332578326361193 : Int) * 1) * (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) = (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908 : Int) * 1 * 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH1)) = N3.frac (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908) (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908 : Int) * 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 = (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908 : Int) * 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P06LogY ^ 2) * q11EdgeS001G039082P06LogH1)) = q11EdgeS001G039082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 0 5 q11EdgeS001G039082P06LogH1 q11EdgeS001G039082P06LogH0 q11EdgeS001G039082P06LogH1_exact hBridge32
theorem q11EdgeS001G039082P06LogP0_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P06LogP0 := by
  have hBridge1 : q11EdgeS001G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P06LogP1_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P06LogP1 := by
  have hBridge1 : q11EdgeS001G039082P06LogP1 = N3.frac (16162961814359341641) (297827230794317779401289) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16162961814359341641 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 1 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP0 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16162961814359341641 : Int) * 297827230794317779401289 = (16162961814359341641 : Int) * 297827230794317779401289 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP0 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 0 q11EdgeS001G039082P06LogP0 q11EdgeS001G039082P06LogP1 q11EdgeS001G039082P06LogP0_exact hBridge19
theorem q11EdgeS001G039082P06LogP2_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P06LogP2 := by
  have hBridge1 : q11EdgeS001G039082P06LogP2 = N3.frac (261241334612438221039455319962956572881) (88701059402611828588614657271934815595294861521) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP1 = N3.frac (16162961814359341641) (297827230794317779401289) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16162961814359341641 : Int) * (16162961814359341641 : Int) * (88701059402611828588614657271934815595294861521 : Int) = (261241334612438221039455319962956572881 : Int) * 297827230794317779401289 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP1 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (261241334612438221039455319962956572881) (88701059402611828588614657271934815595294861521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261241334612438221039455319962956572881 : Int) * 88701059402611828588614657271934815595294861521 = (261241334612438221039455319962956572881 : Int) * 88701059402611828588614657271934815595294861521 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP1 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 1 q11EdgeS001G039082P06LogP1 q11EdgeS001G039082P06LogP2 q11EdgeS001G039082P06LogP1_exact hBridge19
theorem q11EdgeS001G039082P06LogP3_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P06LogP3 := by
  have hBridge1 : q11EdgeS001G039082P06LogP3 = N3.frac (4222433715673110345971471373279857582437579840244794637721) (26417590890402164209006366822951500202893518598459644298893561543900569) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP2 = N3.frac (261241334612438221039455319962956572881) (88701059402611828588614657271934815595294861521) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (88701059402611828588614657271934815595294861521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26417590890402164209006366822951500202893518598459644298893561543900569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261241334612438221039455319962956572881 : Int) * (16162961814359341641 : Int) * (26417590890402164209006366822951500202893518598459644298893561543900569 : Int) = (4222433715673110345971471373279857582437579840244794637721 : Int) * 88701059402611828588614657271934815595294861521 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP2 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (4222433715673110345971471373279857582437579840244794637721) (26417590890402164209006366822951500202893518598459644298893561543900569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26417590890402164209006366822951500202893518598459644298893561543900569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26417590890402164209006366822951500202893518598459644298893561543900569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4222433715673110345971471373279857582437579840244794637721 : Int) * 26417590890402164209006366822951500202893518598459644298893561543900569 = (4222433715673110345971471373279857582437579840244794637721 : Int) * 26417590890402164209006366822951500202893518598459644298893561543900569 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP2 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 2 q11EdgeS001G039082P06LogP2 q11EdgeS001G039082P06LogP3 q11EdgeS001G039082P06LogP2_exact hBridge19
theorem q11EdgeS001G039082P06LogP4_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P06LogP4 := by
  have hBridge1 : q11EdgeS001G039082P06LogP4 = N3.frac (68247034910087912088948923431011944302755867572372248861618569332720664640161) (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP3 = N3.frac (4222433715673110345971471373279857582437579840244794637721) (26417590890402164209006366822951500202893518598459644298893561543900569) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (26417590890402164209006366822951500202893518598459644298893561543900569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4222433715673110345971471373279857582437579840244794637721 : Int) * (16162961814359341641 : Int) * (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 : Int) = (68247034910087912088948923431011944302755867572372248861618569332720664640161 : Int) * 26417590890402164209006366822951500202893518598459644298893561543900569 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP3 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (68247034910087912088948923431011944302755867572372248861618569332720664640161) (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68247034910087912088948923431011944302755867572372248861618569332720664640161 : Int) * 7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 = (68247034910087912088948923431011944302755867572372248861618569332720664640161 : Int) * 7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP3 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 3 q11EdgeS001G039082P06LogP3 q11EdgeS001G039082P06LogP4 q11EdgeS001G039082P06LogP3_exact hBridge19
theorem q11EdgeS001G039082P06LogP5_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P06LogP5 := by
  have hBridge1 : q11EdgeS001G039082P06LogP5 = N3.frac (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201) (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP4 = N3.frac (68247034910087912088948923431011944302755867572372248861618569332720664640161) (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68247034910087912088948923431011944302755867572372248861618569332720664640161 : Int) * (16162961814359341641 : Int) * (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 : Int) = (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201 : Int) * 7867877939145672285569475405353368894706292431028531759867356164938848024703479383306566433441 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP4 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201) (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201 : Int) * 2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 = (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201 : Int) * 2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP4 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 4 q11EdgeS001G039082P06LogP4 q11EdgeS001G039082P06LogP5 q11EdgeS001G039082P06LogP4_exact hBridge19
theorem q11EdgeS001G039082P06LogP6_exact : (q11EdgeS001G039082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P06LogP6 := by
  have hBridge1 : q11EdgeS001G039082P06LogP6 = N3.frac (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841) (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761) := rfl
  have hBridge2 : q11EdgeS001G039082P06LogP5 = N3.frac (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201) (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449) := rfl
  have hBridge3 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hInt4 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge8 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge10 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge9.trans hBridge8
  have hInt11 : (2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1103074219194999847994645698596162563254221124893046434019480836526869961927714412438460128244201 : Int) * (16162961814359341641 : Int) * (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 : Int) = (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841 : Int) * 2343268298843459476521506270186748169057838644852828776535207270510968391510003757965453183988308462204515185048105449 * 297827230794317779401289 := rfl
  have hBridge15 : (q11EdgeS001G039082P06LogP5 * (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841) (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841 : Int) * 697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 = (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841 : Int) * 697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 := rfl
  have hBridge19 : (q11EdgeS001G039082P06LogP5 * (q11EdgeS001G039082P06LogY ^ 2)) = q11EdgeS001G039082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06LogY ^ 2) 5 q11EdgeS001G039082P06LogP5 q11EdgeS001G039082P06LogP6 q11EdgeS001G039082P06LogP5_exact hBridge19
def q11EdgeS001G039082P06LogPositive : QI := ⟨((372961674937 : Rat) / 549755813888), ((186480837469 : Rat) / 274877906944)⟩
theorem q11EdgeS001G039082P06LogPositive_exact : logPos q11EdgeS001G039082P06LogArgument q11EdgeS001G039082P06LogK = q11EdgeS001G039082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P06LogArgument q11EdgeS001G039082P06LogK q11EdgeS001G039082P06LogDown q11EdgeS001G039082P06LogUp q11EdgeS001G039082P06LogY q11EdgeS001G039082P06LogH0 q11EdgeS001G039082P06LogP6 q11EdgeS001G039082P06LogPositive
    q11EdgeS001G039082P06LogDown_exact q11EdgeS001G039082P06LogUp_exact q11EdgeS001G039082P06LogY_exact q11EdgeS001G039082P06LogH0_exact q11EdgeS001G039082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06LogDown = N3.frac (270857588323) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082P06LogUp = N3.frac (1083430353293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P06LogY = N3.frac (-4020318621) (545735495267) := rfl
  have hBridge7 : q11EdgeS001G039082P06LogH0 = N3.frac (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908) (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715) := rfl
  have hBridge8 : q11EdgeS001G039082P06LogP6 = N3.frac (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841) (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270857588323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270857588322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545735495267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545735495266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4020318621 : Int) * 1 < (0 : Int) * 545735495267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4020318620 rfl
  have hBridge16 : q11EdgeS001G039082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P06LogY) = N3.frac (4020318621) (545735495267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4020318621) (545735495267))
  have hInt18 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4020318621 : Int) * (82015874136957243276551544231000658597498230240815818488556084806638842833756582213938279982677288014797364055010051908 : Int) * (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) = (-329729946010401509425547225938197073222785879051697149300898103150985324266443994856013472759069058439669966252072980027908978868 : Int) * 545735495267 * 82014390459521081678252719456536185917024352569849007178732254467883893702850131528790861439590796177158031476683690715 := rfl
  have hBridge22 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0) = N3.frac (-329729946010401509425547225938197073222785879051697149300898103150985324266443994856013472759069058439669966252072980027908978868) (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-329729946010401509425547225938197073222785879051697149300898103150985324266443994856013472759069058439669966252072980027908978868 : Int) * (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) = (-659459892020803018851094451876394146445571758103394298601796206301970648532887989712026945518138116879339932504145960055817957736 : Int) * 1 * 44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) = N3.frac (-659459892020803018851094451876394146445571758103394298601796206301970648532887989712026945518138116879339932504145960055817957736) (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380862858242857159788182648965208453307186213461051770649191343880261532635397512534256821285899106757470690883253210356203299161940269229775116522539187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4020318621 : Int) * (17828946483253028862943587847242275461361472067740972466381672547978334049346900069252990098117550703936955636073841 : Int) * (380862858242857159788182648965208453307186213461051770649191343880261532635397512534256821285899106757470690883253210356203299161940269229775116522539187 : Int) = (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 545735495267 * 697889108452659411188423040319009306041218243918780653112689526451222361984941334783945993651348491548200733470494922672349092500246958523761 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) = N3.frac (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261) (380862858242857159788182648965208453307186213461051770649191343880261532635397512534256821285899106757470690883253210356203299161940269229775116522539187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545735495267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4020318621 : Int) * (-4020318621 : Int) * (297827230794317779401289 : Int) = (16162961814359341641 : Int) * 545735495267 * 545735495267 := rfl
  have hBridge37 : (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) = N3.frac (16162961814359341641) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P06LogY ^ 2) = (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogY) := pow_two q11EdgeS001G039082P06LogY
  have hBridge39 : (q11EdgeS001G039082P06LogY ^ 2) = N3.frac (16162961814359341641) (297827230794317779401289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297827230794317779401289 - (16162961814359341641 : Int) * 1) * (297827230794317779401289 : Int) = (297811067832503420059648 : Int) * 1 * 297827230794317779401289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2)) = N3.frac (297811067832503420059648) (297827230794317779401289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (380862858242857159788182648965208453307186213461051770649191343880261532635397512534256821285899106757470690883253210356203299161940269229775116522539187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297827230794317779401289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (380842188971555576364751979795508952996733438698686101818287321930737975339458837720423192050222259277160479717491526071851175339456746814211304596701184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297811067832503420059648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 297827230794317779401289 * (380842188971555576364751979795508952996733438698686101818287321930737975339458837720423192050222259277160479717491526071851175339456746814211304596701184 : Int) = (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 380862858242857159788182648965208453307186213461051770649191343880261532635397512534256821285899106757470690883253210356203299161940269229775116522539187 * (297811067832503420059648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))) = N3.frac (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261) (380842188971555576364751979795508952996733438698686101818287321930737975339458837720423192050222259277160479717491526071851175339456746814211304596701184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (380842188971555576364751979795508952996733438698686101818287321930737975339458837720423192050222259277160479717491526071851175339456746814211304596701184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * (190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 : Int) = (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 1 * 380842188971555576364751979795508952996733438698686101818287321930737975339458837720423192050222259277160479717491526071851175339456746814211304596701184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2)))) = N3.frac (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261) (190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G039082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G039082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G039082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1083430353293 : Int) * 274877906944 - (270857588323 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083430353292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270857588323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1083430353292 : Int) = (1 : Int) * 1099511627776 * (270857588323 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) / q11EdgeS001G039082P06LogDown) = N3.frac (1) (1083430353292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-659459892020803018851094451876394146445571758103394298601796206301970648532887989712026945518138116879339932504145960055817957736 : Int) * 190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 - (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905) * (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) = (-14028175331101624910025017559119267216034769301375689967800793945556591262028983239382026512622242167706488552037343530942464264802589715224589135254657 : Int) * 44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 * 190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) = N3.frac (-14028175331101624910025017559119267216034769301375689967800793945556591262028983239382026512622242167706488552037343530942464264802589715224589135254657) (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14028175331101624910025017559119267216034769301375689967800793945556591262028983239382026512622242167706488552037343530942464264802589715224589135254657 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960) * (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Int) = (61599831436031102025322378013229160291453365706895942667919302740530731012382318554125201193775805410588871735902293714236755174085421526332364596079439677591371267407 : Int) * 952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogK : Rat) * L2.lo)) = N3.frac (61599831436031102025322378013229160291453365706895942667919302740530731012382318554125201193775805410588871735902293714236755174085421526332364596079439677591371267407) (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-659459892020803018851094451876394146445571758103394298601796206301970648532887989712026945518138116879339932504145960055817957736 : Int) * 190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 + (71678045539434616592342563094817423535722892165910405011242534637761812283147675237043985651390606141949400753758562303293261 : Int) * 44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905) * (136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280 : Int) = (-2004025047300232130003573834619830260241229053992865574232365512618238514703561875279525733572017048032819454513926716719486120758368882519852300331721 : Int) * 44758163996447857225308807395802382501734475616606572144093685281218090275377299059340772637398655753556188580454749315051974345905 * 190421094485777788182375989897754476498366719349343050909143660965368987669729418860211596025111129638580239858745763035925587669728373407105652298350592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) = N3.frac (-2004025047300232130003573834619830260241229053992865574232365512618238514703561875279525733572017048032819454513926716719486120758368882519852300331721) (136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083430353292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2004025047300232130003573834619830260241229053992865574232365512618238514703561875279525733572017048032819454513926716719486120758368882519852300331721 : Int) * 1083430353292 + (1 : Int) * 136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280) * (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) = (-14028175330222837021596453610558338078759532929841111654830971562693169132785741077693497810338152790872026956564865002629720271063889010297741112503167 : Int) * 136015067489841277273125707069824626070261942392387893506531186403834991192663870614436854303650806884700171327675545025661134049805981005075465927393280 * 1083430353292 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) / q11EdgeS001G039082P06LogDown)) = N3.frac (-14028175330222837021596453610558338078759532929841111654830971562693169132785741077693497810338152790872026956564865002629720271063889010297741112503167) (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14028175330222837021596453610558338078759532929841111654830971562693169132785741077693497810338152790872026956564865002629720271063889010297741112503167 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960) * (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Int) = (61599831436114909769289498128603708066549030334068732307913128269592061558169077021467136698749477940871418692498480750417789757466352381139882216271026350091555160753 : Int) * 952105472428888940911879949488772382491833596746715254545718304826844938348647094301057980125555648192901199293728815179627938348641867035528261491752960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) / q11EdgeS001G039082P06LogDown)) + ((q11EdgeS001G039082P06LogK : Rat) * L2.hi)) = N3.frac (61599831436114909769289498128603708066549030334068732307913128269592061558169077021467136698749477940871418692498480750417789757466352381139882216271026350091555160753) (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745923349874 : Int) * 90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 ≤ (61599831436031102025322378013229160291453365706895942667919302740530731012382318554125201193775805410588871735902293714236755174085421526332364596079439677591371267407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4492531954936822245745632473032246737914961596793955745820277782885979342085471453389416748874044810133350678304937302398794472201876082972991810489253198626744696832 rfl
  have hInt115 : (61599831436031102025322378013229160291453365706895942667919302740530731012382318554125201193775805410588871735902293714236755174085421526332364596079439677591371267407 : Int) * 1099511627776 < ((745923349874 : Int)+1) * 90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86307321601590214508088133461794831365325394538261133684580408941475911293275922885319268184364523323497516258734325009501147768383629119847620285510746801373255303167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogK : Rat) * L2.lo))) = N3.frac (745923349874) 1099511627776 := root129_rdn_cert (745923349874 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745923349876 : Int)-1) * 90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 < (61599831436114909769289498128603708066549030334068732307913128269592061558169077021467136698749477940871418692498480750417789757466352381139882216271026350091555160753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5840267387932267370293814653518536978012703346179004362987532792913389720406520174691959611375334126730912207624016383416133879133184618805566975353861430824379875327 rfl
  have hInt119 : (61599831436114909769289498128603708066549030334068732307913128269592061558169077021467136698749477940871418692498480750417789757466352381139882216271026350091555160753 : Int) * 1099511627776 ≤ (745923349876 : Int) * 90799853556527036753833765934827078103240356135055089430400686724361890635361394338708684933238568133630866937039262311899942240585505202820612096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84959586168594769383539951281308541125227652788876085067413153931448500914954874164016725321863234006899954729415245928483808361452320584015045120646138569175620124672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) / q11EdgeS001G039082P06LogDown)) + ((q11EdgeS001G039082P06LogK : Rat) * L2.hi))) = N3.frac (745923349876) 1099511627776 := root129_rup_cert (745923349876 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P06LogPositive.lo = N3.frac (372961674937) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G039082P06LogPositive.hi = N3.frac (186480837469) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745923349874 : Int) * 549755813888 = (372961674937 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogK : Rat) * L2.lo))) = q11EdgeS001G039082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745923349876 : Int) * 274877906944 = (186480837469 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P06LogY * q11EdgeS001G039082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P06LogY) * q11EdgeS001G039082P06LogP6) / ((1 : Rat) - (q11EdgeS001G039082P06LogY ^ 2))))) + ((q11EdgeS001G039082P06LogUp - q11EdgeS001G039082P06LogDown) / q11EdgeS001G039082P06LogDown)) + ((q11EdgeS001G039082P06LogK : Rat) * L2.hi))) = q11EdgeS001G039082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P06LogValue : QI := ⟨((372961674937 : Rat) / 549755813888), ((186480837469 : Rat) / 274877906944)⟩
theorem q11EdgeS001G039082P06LogValue_exact : logI q11EdgeS001G039082P06LogArgument = q11EdgeS001G039082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P06LogArgument q11EdgeS001G039082P06LogK q11EdgeS001G039082P06LogPositive q11EdgeS001G039082P06LogValue q11EdgeS001G039082P06LogK_exact q11EdgeS001G039082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06LogArgument = N3.frac (49636668897212661102563316720051190082054721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (49636668897212661102563316720051190082054721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49636668897212661102563316720051190082054720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P06LogPositive.lo = N3.frac (372961674937) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G039082P06LogPositive.hi = N3.frac (186480837469) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G039082P06LogValue.lo = N3.frac (372961674937) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G039082P06LogValue.hi = N3.frac (186480837469) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372961674937 : Int) * 549755813888 = (372961674937 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G039082P06LogPositive.lo = q11EdgeS001G039082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186480837469 : Int) * 274877906944 = (186480837469 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G039082P06LogPositive.hi = q11EdgeS001G039082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P06AtanMagnitude : Rat := ((2336854812364411703563 : Rat) / 233012915850000000000)
def q11EdgeS001G039082P06AtanReduced : Rat := ((233012915850000000000 : Rat) / 2336854812364411703563)
def q11EdgeS001G039082P06AtanRatio : Rat := ((233012915850000000000 : Rat) / 2336854812364411703563)
def q11EdgeS001G039082P06AtanDown : Rat := ((109634714593 : Rat) / 1099511627776)
def q11EdgeS001G039082P06AtanUp : Rat := ((54817357297 : Rat) / 549755813888)
def q11EdgeS001G039082P06AtanIndex : Nat := 0
theorem q11EdgeS001G039082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P06AtanArgument = q11EdgeS001G039082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P06AtanArgument = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (0 : Int) * 233012915850000000000 ≤ (2336854812364411703563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336854812364411703563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P06AtanMagnitude = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2336854812364411703563 : Int) * 233012915850000000000 = (2336854812364411703563 : Int) * 233012915850000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P06AtanArgument = q11EdgeS001G039082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P06AtanMagnitude = q11EdgeS001G039082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P06AtanMagnitude = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt5 : (1 : Int) * 233012915850000000000 < (2336854812364411703563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103841896514411703562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (233012915850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 233012915850000000000 * (2336854812364411703563 : Int) = (233012915850000000000 : Int) * 1 * (2336854812364411703563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P06AtanMagnitude) = N3.frac (233012915850000000000) (2336854812364411703563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P06AtanReduced = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hInt14 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (233012915850000000000 : Int) * 2336854812364411703563 = (233012915850000000000 : Int) * 2336854812364411703563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P06AtanMagnitude) = q11EdgeS001G039082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P06AtanIndex_exact : atIdx q11EdgeS001G039082P06AtanReduced = q11EdgeS001G039082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P06AtanReduced = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2336854812364411703563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2336854812364411703562 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (233012915850000000000 : Int) * 8 < (1 : Int) * 2336854812364411703563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472751485564411703562 rfl
  have hBridge13 : q11EdgeS001G039082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P06AtanIndex]
theorem q11EdgeS001G039082P06AtanRatio_exact : (q11EdgeS001G039082P06AtanReduced - (q11EdgeS001G039082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P06AtanReduced * ((q11EdgeS001G039082P06AtanIndex : Rat) / 4)) = q11EdgeS001G039082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P06AtanReduced = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((233012915850000000000 : Int) * 1 - (0 : Int) * 2336854812364411703563) * (2336854812364411703563 : Int) = (233012915850000000000 : Int) * 2336854812364411703563 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P06AtanReduced - ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (233012915850000000000) (2336854812364411703563) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233012915850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2336854812364411703563 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P06AtanReduced * ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P06AtanReduced * ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (233012915850000000000 : Int) * 1 * (2336854812364411703563 : Int) = (233012915850000000000 : Int) * 2336854812364411703563 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P06AtanReduced - ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P06AtanReduced * ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (233012915850000000000) (2336854812364411703563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P06AtanRatio = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hInt35 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2336854812364411703563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (233012915850000000000 : Int) * 2336854812364411703563 = (233012915850000000000 : Int) * 2336854812364411703563 := rfl
  have hBridge38 : ((q11EdgeS001G039082P06AtanReduced - ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P06AtanReduced * ((q11EdgeS001G039082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P06AtanDown_exact : rdn q11EdgeS001G039082P06AtanRatio = q11EdgeS001G039082P06AtanDown := by
  have hBridge1 : q11EdgeS001G039082P06AtanRatio = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hInt2 : 0 < (2336854812364411703563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109634714593 : Int) * 2336854812364411703563 ≤ (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214766019121573805141 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 < ((109634714593 : Int)+1) * 2336854812364411703563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2122088793242837898421 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P06AtanRatio) = N3.frac (109634714593) 1099511627776 := root129_rdn_cert (109634714593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109634714593 : Int) * 1099511627776 = (109634714593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P06AtanRatio) = q11EdgeS001G039082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P06AtanUp_exact : rup q11EdgeS001G039082P06AtanRatio = q11EdgeS001G039082P06AtanUp := by
  have hBridge1 : q11EdgeS001G039082P06AtanRatio = N3.frac (233012915850000000000) (2336854812364411703563) := rfl
  have hInt2 : 0 < (2336854812364411703563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109634714594 : Int)-1) * 2336854812364411703563 < (233012915850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214766019121573805140 rfl
  have hInt4 : (233012915850000000000 : Int) * 1099511627776 ≤ (109634714594 : Int) * 2336854812364411703563 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2122088793242837898422 rfl
  have hBridge5 : (rup q11EdgeS001G039082P06AtanRatio) = N3.frac (109634714594) 1099511627776 := root129_rup_cert (109634714594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P06AtanUp = N3.frac (54817357297) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109634714594 : Int) * 549755813888 = (54817357297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P06AtanRatio) = q11EdgeS001G039082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P06AtanH0 : Rat := ((8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G039082P06AtanH1 : Rat := ((2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G039082P06AtanH2 : Rat := ((1215796090087628840705814849840150539791669466617125142261338098986722238213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G039082P06AtanH3 : Rat := ((143578876160650586008083975563080976824671669967039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082P06AtanH4 : Rat := ((13190006079965923817367095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P06AtanP1 : Rat := ((12019770643888567155649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P06AtanP2 : Rat := ((144474886331685380273397275214712154192611201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P06AtanP3 : Rat := ((1736554997508729533332930148435878223479361105901970287964707824449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P06AtanP4 : Rat := ((20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P06AtanP5 : Rat := ((250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P06AtanP6 : Rat := ((3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P06AtanH6_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 6 0 = q11EdgeS001G039082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P06AtanH5_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 5 1 = q11EdgeS001G039082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12019770643888567155649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH6)) = q11EdgeS001G039082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 5 0 q11EdgeS001G039082P06AtanH6 q11EdgeS001G039082P06AtanH5 q11EdgeS001G039082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8670cce0b626b3c : q11EdgeS001G039082P06AtanH4 = N3.frac (13190006079965923817367095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanH4_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 4 2 = q11EdgeS001G039082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH4 = N3.frac (13190006079965923817367095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8670cce0b626b3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12019770643888567155649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12019770643888567155649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH5) = N3.frac (-12019770643888567155649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12019770643888567155649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190006079965923817367095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH5)) = N3.frac (13190006079965923817367095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190006079965923817367095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190006079965923817367095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH5)) = q11EdgeS001G039082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 4 1 q11EdgeS001G039082P06AtanH5 q11EdgeS001G039082P06AtanH4 q11EdgeS001G039082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c65a1990b7fab618 : q11EdgeS001G039082P06AtanH3 = N3.frac (143578876160650586008083975563080976824671669967039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanH3_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 3 3 = q11EdgeS001G039082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH3 = N3.frac (143578876160650586008083975563080976824671669967039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c65a1990b7fab618
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH4 = N3.frac (13190006079965923817367095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8670cce0b626b3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12019770643888567155649 : Int) * (13190006079965923817367095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-158540847872686127725831839404434588752235969655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH4) = N3.frac (-158540847872686127725831839404434588752235969655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-158540847872686127725831839404434588752235969655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143578876160650586008083975563080976824671669967039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH4)) = N3.frac (143578876160650586008083975563080976824671669967039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143578876160650586008083975563080976824671669967039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143578876160650586008083975563080976824671669967039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH4)) = q11EdgeS001G039082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 3 2 q11EdgeS001G039082P06AtanH4 q11EdgeS001G039082P06AtanH3 q11EdgeS001G039082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e80ea3420b4889e2 : q11EdgeS001G039082P06AtanH2 = N3.frac (1215796090087628840705814849840150539791669466617125142261338098986722238213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanH2_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 2 4 = q11EdgeS001G039082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH2 = N3.frac (1215796090087628840705814849840150539791669466617125142261338098986722238213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e80ea3420b4889e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH3 = N3.frac (143578876160650586008083975563080976824671669967039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c65a1990b7fab618
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12019770643888567155649 : Int) * (143578876160650586008083975563080976824671669967039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1725785160758299939082063634938398335355374783535759143386999701812653311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH3) = N3.frac (-1725785160758299939082063634938398335355374783535759143386999701812653311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1725785160758299939082063634938398335355374783535759143386999701812653311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215796090087628840705814849840150539791669466617125142261338098986722238213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH3)) = N3.frac (1215796090087628840705814849840150539791669466617125142261338098986722238213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215796090087628840705814849840150539791669466617125142261338098986722238213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215796090087628840705814849840150539791669466617125142261338098986722238213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH3)) = q11EdgeS001G039082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 2 3 q11EdgeS001G039082P06AtanH3 q11EdgeS001G039082P06AtanH2 q11EdgeS001G039082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f42f645b6eb520b : q11EdgeS001G039082P06AtanH1 = N3.frac (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanH1_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 1 5 = q11EdgeS001G039082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH1 = N3.frac (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f42f645b6eb520b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH2 = N3.frac (1215796090087628840705814849840150539791669466617125142261338098986722238213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e80ea3420b4889e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12019770643888567155649 : Int) * (1215796090087628840705814849840150539791669466617125142261338098986722238213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14613590152589780910614216453650879911585800598264645036987170161870673684105218769185540426615237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH2) = N3.frac (-14613590152589780910614216453650879911585800598264645036987170161870673684105218769185540426615237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14613590152589780910614216453650879911585800598264645036987170161870673684105218769185540426615237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH2)) = N3.frac (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH2)) = q11EdgeS001G039082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 1 4 q11EdgeS001G039082P06AtanH2 q11EdgeS001G039082P06AtanH1 q11EdgeS001G039082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba094f6808004ad5 : q11EdgeS001G039082P06AtanH0 = N3.frac (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanH0_exact : hsum (-q11EdgeS001G039082P06AtanDown ^ 2) 0 6 = q11EdgeS001G039082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge8 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (-12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P06AtanH0 = N3.frac (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba094f6808004ad5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P06AtanH1 = N3.frac (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f42f645b6eb520b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12019770643888567155649 : Int) * (2452451436336061364255635854172181812454537922723669304251845886872793109592534616507335669985130043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29477903780034541665478860039801172885659264838277381229603748066281451175749486876330820901788496596410694393433887062907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH1) = N3.frac (-29477903780034541665478860039801172885659264838277381229603748066281451175749486876330820901788496596410694393433887062907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29477903780034541665478860039801172885659264838277381229603748066281451175749486876330820901788496596410694393433887062907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH1)) = N3.frac (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P06AtanDown ^ 2)) * q11EdgeS001G039082P06AtanH1)) = q11EdgeS001G039082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P06AtanDown ^ 2) 0 5 q11EdgeS001G039082P06AtanH1 q11EdgeS001G039082P06AtanH0 q11EdgeS001G039082P06AtanH1_exact hBridge33
theorem q11EdgeS001G039082P06AtanP0_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b18c5da446ef2fb9 : q11EdgeS001G039082P06AtanP1 = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP1_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP1 = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b18c5da446ef2fb9
  have hBridge2 : q11EdgeS001G039082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP0 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12019770643888567155649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12019770643888567155649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP0 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 0 q11EdgeS001G039082P06AtanP0 q11EdgeS001G039082P06AtanP1 q11EdgeS001G039082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_506ce56094b84f1d : q11EdgeS001G039082P06AtanP2 = N3.frac (144474886331685380273397275214712154192611201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP2_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP2 = N3.frac (144474886331685380273397275214712154192611201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_506ce56094b84f1d
  have hBridge2 : q11EdgeS001G039082P06AtanP1 = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b18c5da446ef2fb9
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12019770643888567155649 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (144474886331685380273397275214712154192611201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP1 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (144474886331685380273397275214712154192611201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144474886331685380273397275214712154192611201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (144474886331685380273397275214712154192611201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP1 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 1 q11EdgeS001G039082P06AtanP1 q11EdgeS001G039082P06AtanP2 q11EdgeS001G039082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34fee95d7b71159e : q11EdgeS001G039082P06AtanP3 = N3.frac (1736554997508729533332930148435878223479361105901970287964707824449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP3_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP3 = N3.frac (1736554997508729533332930148435878223479361105901970287964707824449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34fee95d7b71159e
  have hBridge2 : q11EdgeS001G039082P06AtanP2 = N3.frac (144474886331685380273397275214712154192611201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_506ce56094b84f1d
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144474886331685380273397275214712154192611201 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1736554997508729533332930148435878223479361105901970287964707824449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP2 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (1736554997508729533332930148435878223479361105901970287964707824449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1736554997508729533332930148435878223479361105901970287964707824449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1736554997508729533332930148435878223479361105901970287964707824449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP2 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 2 q11EdgeS001G039082P06AtanP2 q11EdgeS001G039082P06AtanP3 q11EdgeS001G039082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0c02e3ea50fe0b4 : q11EdgeS001G039082P06AtanP4 = N3.frac (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP4_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP4 = N3.frac (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0c02e3ea50fe0b4
  have hBridge2 : q11EdgeS001G039082P06AtanP3 = N3.frac (1736554997508729533332930148435878223479361105901970287964707824449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34fee95d7b71159e
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1736554997508729533332930148435878223479361105901970287964707824449 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP3 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP3 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 3 q11EdgeS001G039082P06AtanP3 q11EdgeS001G039082P06AtanP4 q11EdgeS001G039082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d29049db4cb1534f : q11EdgeS001G039082P06AtanP5 = N3.frac (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP5_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP5 = N3.frac (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d29049db4cb1534f
  have hBridge2 : q11EdgeS001G039082P06AtanP4 = N3.frac (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0c02e3ea50fe0b4
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20872992780553411115746631825820486315442685616414911569263524133786197739572982750662401 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP4 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP4 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 4 q11EdgeS001G039082P06AtanP4 q11EdgeS001G039082P06AtanP5 q11EdgeS001G039082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_467c74288ec0026b : q11EdgeS001G039082P06AtanP6 = N3.frac (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanP6_exact : (q11EdgeS001G039082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P06AtanP6 = N3.frac (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_467c74288ec0026b
  have hBridge2 : q11EdgeS001G039082P06AtanP5 = N3.frac (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d29049db4cb1534f
  have hBridge3 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109634714593 : Int) * (109634714593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12019770643888567155649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P06AtanDown ^ 2) = (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanDown) := pow_two q11EdgeS001G039082P06AtanDown
  have hBridge10 : (q11EdgeS001G039082P06AtanDown ^ 2) = N3.frac (12019770643888567155649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250888585873793888047459696401370094958762559242249148330134290751735696721996565688904354874296872827219053249 : Int) * (12019770643888567155649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P06AtanP5 * (q11EdgeS001G039082P06AtanDown ^ 2)) = N3.frac (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P06AtanP5 * (q11EdgeS001G039082P06AtanDown ^ 2)) = q11EdgeS001G039082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P06AtanDown ^ 2) 5 q11EdgeS001G039082P06AtanP5 q11EdgeS001G039082P06AtanP6 q11EdgeS001G039082P06AtanP5_exact hBridge19
def q11EdgeS001G039082P06AtanSeries : QI := ⟨((15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Rat) / (45045 * 2 ^ 520)), ((15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P06AtanShifted : QI := ⟨((15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Rat) / (45045 * 2 ^ 520)), ((15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P06AtanPositive : QI := ⟨((4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G039082P06AtanValue : QI := ⟨((1617835307793 : Rat) / 1099511627776), ((1617835307795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_02d373b5ff722210 : q11EdgeS001G039082P06AtanSeries.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e79184a01e756916 : q11EdgeS001G039082P06AtanSeries.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanSeries_exact : atser q11EdgeS001G039082P06AtanRatio = q11EdgeS001G039082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P06AtanRatio q11EdgeS001G039082P06AtanDown q11EdgeS001G039082P06AtanUp q11EdgeS001G039082P06AtanH0 q11EdgeS001G039082P06AtanP6 q11EdgeS001G039082P06AtanSeries
    q11EdgeS001G039082P06AtanDown_exact q11EdgeS001G039082P06AtanUp_exact q11EdgeS001G039082P06AtanH0_exact q11EdgeS001G039082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06AtanDown = N3.frac (109634714593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P06AtanUp = N3.frac (54817357297) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P06AtanH0 = N3.frac (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba094f6808004ad5
  have hBridge7 : q11EdgeS001G039082P06AtanP6 = N3.frac (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_467c74288ec0026b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109634714593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109634714593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109634714593 : Int) * (8918017923791103721492281070950634971666771307314982090728630922347062559112605252515390328213889089328993796492136177484933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (977724349810096081058266395266209248310811113779279554669939882585154549360226668208197513973722325767140916758282874387450622012727269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) = N3.frac (977724349810096081058266395266209248310811113779279554669939882585154549360226668208197513973722325767140916758282874387450622012727269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109634714593 : Int) * (3015623259372543635720361565921693013114787011531611319604941802706439253521675406660397417019463636085175268799481480279122602153601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) = N3.frac (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat)) = N3.frac (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((977724349810096081058266395266209248310811113779279554669939882585154549360226668208197513973722325767140916758282874387450622012727269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) - ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat))) = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((977724349810096081058266395266209248310811113779279554669939882585154549360226668208197513973722325767140916758282874387450622012727269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (330616995361321233762640400238591368480201879957251606822295900052095382523140853348399882090883296468140206433213209836790764463565532782199393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15365950742368706111076497591069582646914399113202003330160193871991826315043633766241458209858243932612066659121508418883962990861851212691538718252761793770217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) + ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat))) = N3.frac (15365950742368706111076497591069582646914399113202003330160193871991826315043633766241458209858243932612066659121508418883962990861851212691538718252761793770217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54817357297 : Int) * 1099511627776 - (109634714593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P06AtanUp - q11EdgeS001G039082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15365950742368706111076497591069582646914399113202003330160193871991826315043633766241458209858243932612066659121508418883962990861851212691538718252761793770217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) + ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P06AtanUp - q11EdgeS001G039082P06AtanDown)) = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P06AtanSeries.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d373b5ff722210
  have hBridge52 : q11EdgeS001G039082P06AtanSeries.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e79184a01e756916
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) - ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat))) = q11EdgeS001G039082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanH0) + ((q11EdgeS001G039082P06AtanDown * q11EdgeS001G039082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P06AtanUp - q11EdgeS001G039082P06AtanDown)) = q11EdgeS001G039082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4b3391dbd387dee : q11EdgeS001G039082P06AtanShifted.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6338551e8517f109 : q11EdgeS001G039082P06AtanShifted.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanShifted_exact : atanS q11EdgeS001G039082P06AtanReduced = q11EdgeS001G039082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P06AtanReduced q11EdgeS001G039082P06AtanRatio q11EdgeS001G039082P06AtanIndex q11EdgeS001G039082P06AtanSeries q11EdgeS001G039082P06AtanShifted
    q11EdgeS001G039082P06AtanIndex_exact q11EdgeS001G039082P06AtanRatio_exact q11EdgeS001G039082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06AtanSeries.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d373b5ff722210
  have hBridge5 : q11EdgeS001G039082P06AtanSeries.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e79184a01e756916
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P06AtanSeries.lo) = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P06AtanSeries.hi) = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P06AtanShifted.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b3391dbd387dee
  have hBridge17 : q11EdgeS001G039082P06AtanShifted.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6338551e8517f109
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P06AtanSeries.lo) = q11EdgeS001G039082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P06AtanSeries.hi) = q11EdgeS001G039082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8bdb1513988c56dc : q11EdgeS001G039082P06AtanPositive.lo = N3.frac (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_294fb4505563437b : q11EdgeS001G039082P06AtanPositive.hi = N3.frac (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P06AtanPositive_exact : atanP q11EdgeS001G039082P06AtanMagnitude = q11EdgeS001G039082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P06AtanMagnitude q11EdgeS001G039082P06AtanReduced q11EdgeS001G039082P06AtanShifted q11EdgeS001G039082P06AtanPositive
    q11EdgeS001G039082P06AtanReduced_exact q11EdgeS001G039082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06AtanMagnitude = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (1 : Int) * 233012915850000000000 < (2336854812364411703563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103841896514411703562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P06AtanShifted.lo = N3.frac (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b3391dbd387dee
  have hBridge24 : q11EdgeS001G039082P06AtanShifted.hi = N3.frac (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6338551e8517f109
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15365950742509325274525481461132166694130432289444448933496537497482277040289958636216594552216563121024561654962402822996326752190176666756012259064383634748137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P06AtanShifted.hi) = N3.frac (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15365950742366414935298643634919607548940745675018435531132090118356547804456272745240572843744539521429176837876984207253380823317682252693806209110581151976727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P06AtanShifted.lo) = N3.frac (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P06AtanPositive.lo = N3.frac (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bdb1513988c56dc
  have hBridge46 : q11EdgeS001G039082P06AtanPositive.hi = N3.frac (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294fb4505563437b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P06AtanShifted.hi) = q11EdgeS001G039082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P06AtanShifted.lo) = q11EdgeS001G039082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P06AtanValue_exact : atanI q11EdgeS001G039082P06AtanArgument = q11EdgeS001G039082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P06AtanArgument q11EdgeS001G039082P06AtanMagnitude q11EdgeS001G039082P06AtanPositive q11EdgeS001G039082P06AtanValue
    q11EdgeS001G039082P06AtanMagnitude_exact q11EdgeS001G039082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06AtanArgument = N3.frac (2336854812364411703563) (233012915850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (233012915850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233012915849999999999 rfl
  have hInt7 : (0 : Int) * 233012915850000000000 ≤ (2336854812364411703563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336854812364411703563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P06AtanPositive.lo = N3.frac (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bdb1513988c56dc
  have hBridge10 : q11EdgeS001G039082P06AtanPositive.hi = N3.frac (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294fb4505563437b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617835307793 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 663122358879258830669828669425094887626500820623378372316380572227414119763383061739356141644081664632961889333712580715845716650744798796201014555656730560112748749737951232 rfl
  have hInt13 : (4339192344286205578115613442577242161361731283828170572092835520024268818099476214688122202872028497194297308731324105076726500436951899528121570377313571967198399199114749307 : Int) * 1099511627776 < ((1617835307793 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2285875239774375380025053928446889188605471998656818696529116621290392817417588244754981884532325390544271924396806287256358109771443351805542655949612107839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P06AtanPositive.lo) = N3.frac (1617835307793) 1099511627776 := root129_rdn_cert (1617835307793 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617835307795 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 711171813740324379164016921177584005859160815920077339266483341622350300367888440608004164335974225102907376854154112570691842288385376479204445899979220665878453218101428223 rfl
  have hInt17 : (4339192344288931376531749227731852174021149121317538377498341685754995388538798112333568096926677700337703920452733076230278111569365144770963509346495025163204287046269999749 : Int) * 1099511627776 ≤ (1617835307795 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2237825784913309831530865676694400070372812003360119729579013851895456636813082865886333861840432830074326436876364755401511984133802774122539224605289617734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G039082P06AtanPositive.hi) = N3.frac (1617835307795) 1099511627776 := root129_rup_cert (1617835307795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P06AtanValue.lo = N3.frac (1617835307793) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082P06AtanValue.hi = N3.frac (1617835307795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617835307793 : Int) * 1099511627776 = (1617835307793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P06AtanPositive.lo) = q11EdgeS001G039082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617835307795 : Int) * 1099511627776 = (1617835307795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P06AtanPositive.hi) = q11EdgeS001G039082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P06 : EV := ⟨⟨((-394788085323 : Rat) / 549755813888), ((-789576170643 : Rat) / 1099511627776)⟩, ⟨((372961674937 : Rat) / 1099511627776), ((186480837469 : Rat) / 549755813888)⟩, ⟨((1617835307793 : Rat) / 1099511627776), ((1617835307795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082P06AtU_exact : edge q11EdgeS001G039082P06U q11EdgeS001G039082Y = q11EdgeS001G039082P06 := by
  refine q11Edge082_exact q11EdgeS001G039082P06U q11EdgeS001G039082Y q11EdgeS001G039082P06LogArgument q11EdgeS001G039082P06AtanArgument q11EdgeS001G039082P06LogValue q11EdgeS001G039082P06AtanValue q11EdgeS001G039082P06
    q11EdgeS001G039082P06LogArgument_exact q11EdgeS001G039082P06AtanArgument_exact q11EdgeS001G039082P06LogValue_exact q11EdgeS001G039082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P06U = N3.frac (7010564437093235110689) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (7010564437093235110689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7010564437093235110689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P06LogValue.lo = N3.frac (372961674937) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G039082P06LogValue.hi = N3.frac (186480837469) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372961674937 : Int) * (1099511627776 : Int) = (372961674937 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) = N3.frac (372961674937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186480837469 : Int) * (549755813888 : Int) = (186480837469 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) = N3.frac (186480837469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P06AtanValue.lo = N3.frac (1617835307793) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082P06AtanValue.hi = N3.frac (1617835307795) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372961674937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726549952839 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) - (1 : Rat)) = N3.frac (-726549952839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7010564437093235110689 : Int) * (-726549952839 : Int) * (5518049054080758050398593351680000 : Int) = (-5093525261144860551917031894796071 : Int) * 5018636378809567805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5093525261144860551917031894796071) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1617835307793 : Int) * (8621951647001184453747802112 : Int) = (1767077448909042929151796875 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.lo) = N3.frac (1767077448909042929151796875) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5518049054080758050398593351680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5093525261144860551917031894796071 : Int) * 8621951647001184453747802112 + (1767077448909042929151796875 : Int) * 5518049054080758050398593351680000) * (5518049054080758050398593351680000 : Int) = (-3962595693843073077259881894796071 : Int) * 5518049054080758050398593351680000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.lo)) = N3.frac (-3962595693843073077259881894796071) (5518049054080758050398593351680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186480837469 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363274976419 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) - (1 : Rat)) = N3.frac (-363274976419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7010564437093235110689 : Int) * (-363274976419 : Int) * (2759024527040379025199296675840000 : Int) = (-2546762630568924993739969329842691 : Int) * 5018636378809567805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2546762630568924993739969329842691) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1617835307795 : Int) * (8621951647001184453747802112 : Int) = (1767077448911227425237890625 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.hi) = N3.frac (1767077448911227425237890625) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2759024527040379025199296675840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2546762630568924993739969329842691 : Int) * 8621951647001184453747802112 + (1767077448911227425237890625 : Int) * 2759024527040379025199296675840000) * (2759024527040379025199296675840000 : Int) = (-1981297846917332217663844329842691 : Int) * 2759024527040379025199296675840000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.hi)) = N3.frac (-1981297846917332217663844329842691) (2759024527040379025199296675840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5518049054080758050398593351680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-789576170646 : Int) * 5518049054080758050398593351680000 ≤ (-3962595693843073077259881894796071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2302080786423860635709562006011904 rfl
  have hInt80 : (-3962595693843073077259881894796071 : Int) * 1099511627776 < ((-789576170646 : Int)+1) * 5518049054080758050398593351680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3215968267656897414689031345668095 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.lo))) = N3.frac (-789576170646) 1099511627776 := root129_rdn_cert (-789576170646 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2759024527040379025199296675840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-789576170643 : Int)-1) * 2759024527040379025199296675840000 < (-1981297846917332217663844329842691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255691128256829144620756614774783 rfl
  have hInt84 : (-1981297846917332217663844329842691 : Int) * 1099511627776 ≤ (-789576170643 : Int) * 2759024527040379025199296675840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2503333398783549880578540061065216 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.hi))) = N3.frac (-789576170643) 1099511627776 := root129_rup_cert (-789576170643 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P06.g.lo = N3.frac (-394788085323) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-789576170646 : Int) * 549755813888 = (-394788085323 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.lo))) = q11EdgeS001G039082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P06.g.hi = N3.frac (-789576170643) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-789576170643 : Int) * 1099511627776 = (-789576170643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P06AtanValue.hi))) = q11EdgeS001G039082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P06.l.lo = N3.frac (372961674937) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372961674937 : Int) * 1099511627776 = (372961674937 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.lo) = q11EdgeS001G039082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P06.l.hi = N3.frac (186480837469) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186480837469 : Int) * 549755813888 = (186480837469 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P06LogValue.hi) = q11EdgeS001G039082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P06.a.lo = N3.frac (1617835307793) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1617835307793 : Int) * 1099511627776 = (1617835307793 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082P06AtanValue.lo = q11EdgeS001G039082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P06.a.hi = N3.frac (1617835307795) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1617835307795 : Int) * 1099511627776 = (1617835307795 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082P06AtanValue.hi = q11EdgeS001G039082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P06_exact : edge (q11EdgeS001G039082X - pinnedEdge 6) q11EdgeS001G039082Y = q11EdgeS001G039082P06 := by
  rw [q11EdgeS001G039082P06U_exact]
  exact q11EdgeS001G039082P06AtU_exact

end Li2Lean.P0.Q11Data
end
