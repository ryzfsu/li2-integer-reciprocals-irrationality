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
def q11EdgeS001G039082E0U : Rat := ((12029200815902802915689 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082E0LogArgument : Rat := ((145190327439892931995198543277646559642344721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082E0AtanArgument : Rat := ((12029200815902802915689 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082E0U_exact : q11EdgeS001G039082X = q11EdgeS001G039082E0U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082E0U = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029200815902802915689 : Int) * 5018636378809567805000 = (12029200815902802915689 : Int) * 5018636378809567805000 := rfl
  have hBridge6 : q11EdgeS001G039082X = q11EdgeS001G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G039082E0LogArgument_exact : q11EdgeS001G039082E0U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082E0LogArgument := by
  have hBridge1 : q11EdgeS001G039082E0U = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029200815902802915689 : Int) * (12029200815902802915689 : Int) * (25186711102710811757916620610892518025000000 : Int) = (144701672269316659364196043277646559642344721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082E0U * q11EdgeS001G039082E0U) = N3.frac (144701672269316659364196043277646559642344721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0U ^ 2) = (q11EdgeS001G039082E0U * q11EdgeS001G039082E0U) := pow_two q11EdgeS001G039082E0U
  have hBridge8 : (q11EdgeS001G039082E0U ^ 2) = N3.frac (144701672269316659364196043277646559642344721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144701672269316659364196043277646559642344721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082E0U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082E0LogArgument = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 = (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082E0U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082E0AtanArgument_exact : q11EdgeS001G039082E0U / q11EdgeS001G039082Y = q11EdgeS001G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G039082E0U = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12029200815902802915689 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (12029200815902802915689 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082E0U / q11EdgeS001G039082Y) = N3.frac (12029200815902802915689) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082E0AtanArgument = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12029200815902802915689 : Int) * 699038747550000000000 = (12029200815902802915689 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082E0U / q11EdgeS001G039082Y) = q11EdgeS001G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082E0LogK : Int := 3
def q11EdgeS001G039082E0LogDown : Rat := ((396137601615 : Rat) / 549755813888)
def q11EdgeS001G039082E0LogUp : Rat := ((792275203231 : Rat) / 1099511627776)
def q11EdgeS001G039082E0LogY : Rat := ((-153618212273 : Rat) / 945893415503)
theorem q11EdgeS001G039082E0LogK_exact : logRed q11EdgeS001G039082E0LogArgument = q11EdgeS001G039082E0LogK := by
  have hBridge1 : q11EdgeS001G039082E0LogArgument = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3562708944442932478787540722090564269845681 : Int) * 145190327439892931995198543277646559642344721 + (-20537452313931989144876694113843215478763427 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082E0LogArgument.num = (145190327439892931995198543277646559642344721 : Int) ∧ q11EdgeS001G039082E0LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (3562708944442932478787540722090564269845681) (-20537452313931989144876694113843215478763427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145190327439892931995198543277646559642344721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145190327439892931995198543277646559642344721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145190327439892931995198543277646559642344721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100746844410843247031666482443570072100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145190327439892931995198543277646559642344721 : Int) * 1 * (100746844410843247031666482443570072100000000 : Int) = (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082E0LogArgument / pow2z (2 : Int)) = N3.frac (145190327439892931995198543277646559642344721) (100746844410843247031666482443570072100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100746844410843247031666482443570072100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100746844410843247031666482443570072099999999 rfl
  have hInt41 : (4 : Int) * 100746844410843247031666482443570072100000000 < (145190327439892931995198543277646559642344721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32583604676305807858929700058659390527034162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145190327439892931995198543277646559642344721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G039082E0LogDown_exact : rdn (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK) = q11EdgeS001G039082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogArgument = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201493688821686494063332964887140144200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145190327439892931995198543277646559642344721 : Int) * 1 * (201493688821686494063332964887140144200000000 : Int) = (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK) = N3.frac (145190327439892931995198543277646559642344721) (201493688821686494063332964887140144200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201493688821686494063332964887140144200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792275203230 : Int) * 201493688821686494063332964887140144200000000 ≤ (145190327439892931995198543277646559642344721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3070141824708488391739347214206798030570496 rfl
  have hInt18 : (145190327439892931995198543277646559642344721 : Int) * 1099511627776 < ((792275203230 : Int)+1) * 201493688821686494063332964887140144200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198423546996978005671593617672933346169429503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK)) = N3.frac (792275203230) 1099511627776 := root129_rdn_cert (792275203230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082E0LogDown = N3.frac (396137601615) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792275203230 : Int) * 549755813888 = (396137601615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK)) = q11EdgeS001G039082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082E0LogUp_exact : rup (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK) = q11EdgeS001G039082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G039082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogArgument = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201493688821686494063332964887140144200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145190327439892931995198543277646559642344721 : Int) * 1 * (201493688821686494063332964887140144200000000 : Int) = (145190327439892931995198543277646559642344721 : Int) * 25186711102710811757916620610892518025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK) = N3.frac (145190327439892931995198543277646559642344721) (201493688821686494063332964887140144200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201493688821686494063332964887140144200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792275203231 : Int)-1) * 201493688821686494063332964887140144200000000 < (145190327439892931995198543277646559642344721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3070141824708488391739347214206798030570495 rfl
  have hInt18 : (145190327439892931995198543277646559642344721 : Int) * 1099511627776 ≤ (792275203231 : Int) * 201493688821686494063332964887140144200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198423546996978005671593617672933346169429504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK)) = N3.frac (792275203231) 1099511627776 := root129_rup_cert (792275203231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082E0LogUp = N3.frac (792275203231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792275203231 : Int) * 1099511627776 = (792275203231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082E0LogArgument / pow2z q11EdgeS001G039082E0LogK)) = q11EdgeS001G039082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082E0LogY_exact : logCoordinate q11EdgeS001G039082E0LogDown = q11EdgeS001G039082E0LogY := by
  have hBridge1 : q11EdgeS001G039082E0LogDown = N3.frac (396137601615) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396137601615 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153618212273 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082E0LogDown - (1 : Rat)) = N3.frac (-153618212273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396137601615 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945893415503 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082E0LogDown + (1 : Rat)) = N3.frac (945893415503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153618212273 : Int) * 549755813888 * (945893415503 : Int) = (-153618212273 : Int) * 549755813888 * (945893415503 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082E0LogDown - (1 : Rat)) / (q11EdgeS001G039082E0LogDown + (1 : Rat))) = N3.frac (-153618212273) (945893415503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082E0LogDown = ((q11EdgeS001G039082E0LogDown - (1 : Rat)) / (q11EdgeS001G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082E0LogDown = N3.frac (-153618212273) (945893415503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt23 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153618212273 : Int) * 945893415503 = (-153618212273 : Int) * 945893415503 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082E0LogDown = q11EdgeS001G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082E0LogH0 : Rat := ((2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212 : Rat) / 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785)
def q11EdgeS001G039082E0LogH1 : Rat := ((752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963 : Rat) / 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865)
def q11EdgeS001G039082E0LogH2 : Rat := ((505895195514227390951151997314731085986979689097067108292727545066052211552 : Rat) / 2481740983516446728911465041212080948943512139232337504879834110169799810985)
def q11EdgeS001G039082E0LogH3 : Rat := ((80911723226358081139235794634126812679355749271599 : Rat) / 554756045620727455896590713835502018667873225238133)
def q11EdgeS001G039082E0LogH4 : Rat := ((10054244884688813398611860 : Rat) / 88576720995701169073557891)
def q11EdgeS001G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082E0LogP1 : Rat := ((23598555141952487826529 : Rat) / 894714353491931000743009)
def q11EdgeS001G039082E0LogP2 : Rat := ((556891804787772202872858931330863938396187841 : Rat) / 800513774344484063342843742908372321310062374081)
def q11EdgeS001G039082E0LogP3 : Rat := ((13141841963385682796796317404956057018638626124091050487773307033889 : Rat) / 716231164074010599974448785342591904457002060384512988421308545503549729)
def q11EdgeS001G039082E0LogP4 : Rat := ((310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281 : Rat) / 640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561)
def q11EdgeS001G039082E0LogP5 : Rat := ((7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649 : Rat) / 573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049)
def q11EdgeS001G039082E0LogP6 : Rat := ((172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321 : Rat) / 512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441)
theorem q11EdgeS001G039082E0LogH6_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 6 0 = q11EdgeS001G039082E0LogH6 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082E0LogH5_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 5 1 = q11EdgeS001G039082E0LogH5 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 894714353491931000743009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH6)) = q11EdgeS001G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 5 0 q11EdgeS001G039082E0LogH6 q11EdgeS001G039082E0LogH5 q11EdgeS001G039082E0LogH6_exact hBridge32
theorem q11EdgeS001G039082E0LogH4_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 4 2 = q11EdgeS001G039082E0LogH4 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH4 = N3.frac (10054244884688813398611860) (88576720995701169073557891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9841857888411241008173099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (1 : Int) * (9841857888411241008173099 : Int) = (23598555141952487826529 : Int) * 894714353491931000743009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH5) = N3.frac (23598555141952487826529) (9841857888411241008173099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9841857888411241008173099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88576720995701169073557891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9841857888411241008173099 + (23598555141952487826529 : Int) * 9) * (88576720995701169073557891 : Int) = (10054244884688813398611860 : Int) * 9 * 9841857888411241008173099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH5)) = N3.frac (10054244884688813398611860) (88576720995701169073557891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88576720995701169073557891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88576720995701169073557891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10054244884688813398611860 : Int) * 88576720995701169073557891 = (10054244884688813398611860 : Int) * 88576720995701169073557891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH5)) = q11EdgeS001G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 4 1 q11EdgeS001G039082E0LogH5 q11EdgeS001G039082E0LogH4 q11EdgeS001G039082E0LogH5_exact hBridge32
theorem q11EdgeS001G039082E0LogH3_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 3 3 = q11EdgeS001G039082E0LogH3 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH3 = N3.frac (80911723226358081139235794634126812679355749271599) (554756045620727455896590713835502018667873225238133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH4 = N3.frac (10054244884688813398611860) (88576720995701169073557891) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88576720995701169073557891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79250863660103922270941530547928859809696175034019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (10054244884688813398611860 : Int) * (79250863660103922270941530547928859809696175034019 : Int) = (237265652322022695470609155171136124237082033940 : Int) * 894714353491931000743009 * 88576720995701169073557891 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH4) = N3.frac (237265652322022695470609155171136124237082033940) (79250863660103922270941530547928859809696175034019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79250863660103922270941530547928859809696175034019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554756045620727455896590713835502018667873225238133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79250863660103922270941530547928859809696175034019 + (237265652322022695470609155171136124237082033940 : Int) * 7) * (554756045620727455896590713835502018667873225238133 : Int) = (80911723226358081139235794634126812679355749271599 : Int) * 7 * 79250863660103922270941530547928859809696175034019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH4)) = N3.frac (80911723226358081139235794634126812679355749271599) (554756045620727455896590713835502018667873225238133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554756045620727455896590713835502018667873225238133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554756045620727455896590713835502018667873225238133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80911723226358081139235794634126812679355749271599 : Int) * 554756045620727455896590713835502018667873225238133 = (80911723226358081139235794634126812679355749271599 : Int) * 554756045620727455896590713835502018667873225238133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH4)) = q11EdgeS001G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 3 2 q11EdgeS001G039082E0LogH4 q11EdgeS001G039082E0LogH3 q11EdgeS001G039082E0LogH4_exact hBridge32
theorem q11EdgeS001G039082E0LogH2_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 2 4 = q11EdgeS001G039082E0LogH2 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH2 = N3.frac (505895195514227390951151997314731085986979689097067108292727545066052211552) (2481740983516446728911465041212080948943512139232337504879834110169799810985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH3 = N3.frac (80911723226358081139235794634126812679355749271599) (554756045620727455896590713835502018667873225238133) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (554756045620727455896590713835502018667873225238133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496348196703289345782293008242416189788702427846467500975966822033959962197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (80911723226358081139235794634126812679355749271599 : Int) * (496348196703289345782293008242416189788702427846467500975966822033959962197 : Int) = (1909399762187609033771797814462979239655452250119921463352144606418449871 : Int) * 894714353491931000743009 * 554756045620727455896590713835502018667873225238133 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH3) = N3.frac (1909399762187609033771797814462979239655452250119921463352144606418449871) (496348196703289345782293008242416189788702427846467500975966822033959962197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496348196703289345782293008242416189788702427846467500975966822033959962197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2481740983516446728911465041212080948943512139232337504879834110169799810985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496348196703289345782293008242416189788702427846467500975966822033959962197 + (1909399762187609033771797814462979239655452250119921463352144606418449871 : Int) * 5) * (2481740983516446728911465041212080948943512139232337504879834110169799810985 : Int) = (505895195514227390951151997314731085986979689097067108292727545066052211552 : Int) * 5 * 496348196703289345782293008242416189788702427846467500975966822033959962197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH3)) = N3.frac (505895195514227390951151997314731085986979689097067108292727545066052211552) (2481740983516446728911465041212080948943512139232337504879834110169799810985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2481740983516446728911465041212080948943512139232337504879834110169799810985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2481740983516446728911465041212080948943512139232337504879834110169799810985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505895195514227390951151997314731085986979689097067108292727545066052211552 : Int) * 2481740983516446728911465041212080948943512139232337504879834110169799810985 = (505895195514227390951151997314731085986979689097067108292727545066052211552 : Int) * 2481740983516446728911465041212080948943512139232337504879834110169799810985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH3)) = q11EdgeS001G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 2 3 q11EdgeS001G039082E0LogH3 q11EdgeS001G039082E0LogH2 q11EdgeS001G039082E0LogH3_exact hBridge32
theorem q11EdgeS001G039082E0LogH1_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 1 5 = q11EdgeS001G039082E0LogH1 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH1 = N3.frac (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963) (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH2 = N3.frac (505895195514227390951151997314731085986979689097067108292727545066052211552) (2481740983516446728911465041212080948943512139232337504879834110169799810985) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2481740983516446728911465041212080948943512139232337504879834110169799810985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (505895195514227390951151997314731085986979689097067108292727545066052211552 : Int) * (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) = (11938395667391329950600134804207706592181578057650024749284682950016990732792003157555598185863008 : Int) * 894714353491931000743009 * 2481740983516446728911465041212080948943512139232337504879834110169799810985 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH2) = N3.frac (11938395667391329950600134804207706592181578057650024749284682950016990732792003157555598185863008) (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 + (11938395667391329950600134804207706592181578057650024749284682950016990732792003157555598185863008 : Int) * 3) * (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) = (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963 : Int) * 3 * 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH2)) = N3.frac (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963) (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963 : Int) * 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 = (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963 : Int) * 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH2)) = q11EdgeS001G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 1 4 q11EdgeS001G039082E0LogH2 q11EdgeS001G039082E0LogH1 q11EdgeS001G039082E0LogH2_exact hBridge32
theorem q11EdgeS001G039082E0LogH0_exact : hsum (q11EdgeS001G039082E0LogY ^ 2) 0 6 = q11EdgeS001G039082E0LogH0 := by
  have hBridge1 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt2 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge6 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge8 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E0LogH0 = N3.frac (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212) (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E0LogH1 = N3.frac (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963) (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865) := rfl
  have hInt19 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23598555141952487826529 : Int) * (752088155534506871791657761754841979528148051158178255187440733216625220345514343452827205772580963 : Int) * (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) = (17748193809990399554842120107144930339244277284890572118372169740948635503734400797033219815179183167708906666710551767427 : Int) * 894714353491931000743009 * 2220449279601346625523172880851902818807899419301584691314468150799824688838167020885814822760153865 := rfl
  have hBridge23 : ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH1) = N3.frac (17748193809990399554842120107144930339244277284890572118372169740948635503734400797033219815179183167708906666710551767427) (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 + (17748193809990399554842120107144930339244277284890572118372169740948635503734400797033219815179183167708906666710551767427 : Int) * 1) * (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) = (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212 : Int) * 1 * 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH1)) = N3.frac (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212) (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212 : Int) * 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 = (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212 : Int) * 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082E0LogY ^ 2) * q11EdgeS001G039082E0LogH1)) = q11EdgeS001G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 0 5 q11EdgeS001G039082E0LogH1 q11EdgeS001G039082E0LogH0 q11EdgeS001G039082E0LogH1_exact hBridge32
theorem q11EdgeS001G039082E0LogP0_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082E0LogP0 := by
  have hBridge1 : q11EdgeS001G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082E0LogP1_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082E0LogP1 := by
  have hBridge1 : q11EdgeS001G039082E0LogP1 = N3.frac (23598555141952487826529) (894714353491931000743009) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23598555141952487826529 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 1 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP0 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23598555141952487826529 : Int) * 894714353491931000743009 = (23598555141952487826529 : Int) * 894714353491931000743009 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP0 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 0 q11EdgeS001G039082E0LogP0 q11EdgeS001G039082E0LogP1 q11EdgeS001G039082E0LogP0_exact hBridge19
theorem q11EdgeS001G039082E0LogP2_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082E0LogP2 := by
  have hBridge1 : q11EdgeS001G039082E0LogP2 = N3.frac (556891804787772202872858931330863938396187841) (800513774344484063342843742908372321310062374081) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP1 = N3.frac (23598555141952487826529) (894714353491931000743009) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (800513774344484063342843742908372321310062374081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23598555141952487826529 : Int) * (23598555141952487826529 : Int) * (800513774344484063342843742908372321310062374081 : Int) = (556891804787772202872858931330863938396187841 : Int) * 894714353491931000743009 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP1 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (556891804787772202872858931330863938396187841) (800513774344484063342843742908372321310062374081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (800513774344484063342843742908372321310062374081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (800513774344484063342843742908372321310062374081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556891804787772202872858931330863938396187841 : Int) * 800513774344484063342843742908372321310062374081 = (556891804787772202872858931330863938396187841 : Int) * 800513774344484063342843742908372321310062374081 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP1 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 1 q11EdgeS001G039082E0LogP1 q11EdgeS001G039082E0LogP2 q11EdgeS001G039082E0LogP1_exact hBridge19
theorem q11EdgeS001G039082E0LogP3_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082E0LogP3 := by
  have hBridge1 : q11EdgeS001G039082E0LogP3 = N3.frac (13141841963385682796796317404956057018638626124091050487773307033889) (716231164074010599974448785342591904457002060384512988421308545503549729) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP2 = N3.frac (556891804787772202872858931330863938396187841) (800513774344484063342843742908372321310062374081) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (800513774344484063342843742908372321310062374081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716231164074010599974448785342591904457002060384512988421308545503549729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556891804787772202872858931330863938396187841 : Int) * (23598555141952487826529 : Int) * (716231164074010599974448785342591904457002060384512988421308545503549729 : Int) = (13141841963385682796796317404956057018638626124091050487773307033889 : Int) * 800513774344484063342843742908372321310062374081 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP2 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (13141841963385682796796317404956057018638626124091050487773307033889) (716231164074010599974448785342591904457002060384512988421308545503549729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716231164074010599974448785342591904457002060384512988421308545503549729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716231164074010599974448785342591904457002060384512988421308545503549729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13141841963385682796796317404956057018638626124091050487773307033889 : Int) * 716231164074010599974448785342591904457002060384512988421308545503549729 = (13141841963385682796796317404956057018638626124091050487773307033889 : Int) * 716231164074010599974448785342591904457002060384512988421308545503549729 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP2 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 2 q11EdgeS001G039082E0LogP2 q11EdgeS001G039082E0LogP3 q11EdgeS001G039082E0LogP2_exact hBridge19
theorem q11EdgeS001G039082E0LogP4_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082E0LogP4 := by
  have hBridge1 : q11EdgeS001G039082E0LogP4 = N3.frac (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281) (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP3 = N3.frac (13141841963385682796796317404956057018638626124091050487773307033889) (716231164074010599974448785342591904457002060384512988421308545503549729) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (716231164074010599974448785342591904457002060384512988421308545503549729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13141841963385682796796317404956057018638626124091050487773307033889 : Int) * (23598555141952487826529 : Int) * (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 : Int) = (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281 : Int) * 716231164074010599974448785342591904457002060384512988421308545503549729 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP3 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281) (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281 : Int) * 640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 = (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281 : Int) * 640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP3 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 3 q11EdgeS001G039082E0LogP3 q11EdgeS001G039082E0LogP4 q11EdgeS001G039082E0LogP3_exact hBridge19
theorem q11EdgeS001G039082E0LogP5_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082E0LogP5 := by
  have hBridge1 : q11EdgeS001G039082E0LogP5 = N3.frac (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649) (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP4 = N3.frac (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281) (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310128482239782183018425829431870688565641491624282664079755456471952324678920521356241281 : Int) * (23598555141952487826529 : Int) * (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 : Int) = (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649 : Int) * 640822302915251551377539070952930106438066210476647818561174069494898900097595099822745980594561 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP4 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649) (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649 : Int) * 573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 = (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649 : Int) * 573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP4 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 4 q11EdgeS001G039082E0LogP4 q11EdgeS001G039082E0LogP5 q11EdgeS001G039082E0LogP4_exact hBridge19
theorem q11EdgeS001G039082E0LogP6_exact : (q11EdgeS001G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082E0LogP6 := by
  have hBridge1 : q11EdgeS001G039082E0LogP6 = N3.frac (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321) (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441) := rfl
  have hBridge2 : q11EdgeS001G039082E0LogP5 = N3.frac (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649) (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049) := rfl
  have hBridge3 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hInt4 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge8 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge10 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge9.trans hBridge8
  have hInt11 : (573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7318584089225532633782983464188260457932485529167594619760323713937052348503439179764461909347517406068596743649 : Int) * (23598555141952487826529 : Int) * (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 : Int) = (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321 : Int) * 573352912456029662394540477987334266286375331837625769033251223521166046403245931619123976624530490938094655586584174049 * 894714353491931000743009 := rfl
  have hBridge15 : (q11EdgeS001G039082E0LogP5 * (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321) (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321 : Int) * 512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 = (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321 : Int) * 512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 := rfl
  have hBridge19 : (q11EdgeS001G039082E0LogP5 * (q11EdgeS001G039082E0LogY ^ 2)) = q11EdgeS001G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0LogY ^ 2) 5 q11EdgeS001G039082E0LogP5 q11EdgeS001G039082E0LogP6 q11EdgeS001G039082E0LogP5_exact hBridge19
def q11EdgeS001G039082E0LogPositive : QI := ⟨((1926046367277 : Rat) / 1099511627776), ((1926046367527 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082E0LogPositive_exact : logPos q11EdgeS001G039082E0LogArgument q11EdgeS001G039082E0LogK = q11EdgeS001G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082E0LogArgument q11EdgeS001G039082E0LogK q11EdgeS001G039082E0LogDown q11EdgeS001G039082E0LogUp q11EdgeS001G039082E0LogY q11EdgeS001G039082E0LogH0 q11EdgeS001G039082E0LogP6 q11EdgeS001G039082E0LogPositive
    q11EdgeS001G039082E0LogDown_exact q11EdgeS001G039082E0LogUp_exact q11EdgeS001G039082E0LogY_exact q11EdgeS001G039082E0LogH0_exact q11EdgeS001G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0LogDown = N3.frac (396137601615) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082E0LogUp = N3.frac (792275203231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082E0LogY = N3.frac (-153618212273) (945893415503) := rfl
  have hBridge7 : q11EdgeS001G039082E0LogH0 = N3.frac (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212) (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785) := rfl
  have hBridge8 : q11EdgeS001G039082E0LogP6 = N3.frac (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321) (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396137601615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396137601614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945893415503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945893415502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153618212273 : Int) * 1 < (0 : Int) * 945893415503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153618212272 rfl
  have hBridge16 : q11EdgeS001G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082E0LogY) = N3.frac (153618212273) (945893415503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153618212273) (945893415503))
  have hInt18 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153618212273 : Int) * (2004416035470133179751924876333258163021534802102263861818587659241788986290981553857297798819177334268206888274224714847212 : Int) * (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) = (-307914808020256016158711661132911726376752172299602616578704538854463330728321491285977755209180032478843682877990646879901907778232876 : Int) * 945893415503 * 1986667841660142780197082756226113232682290524817373289700215489500840350787247153060264579003998151100497981607514163079785 := rfl
  have hBridge22 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0) = N3.frac (-307914808020256016158711661132911726376752172299602616578704538854463330728321491285977755209180032478843682877990646879901907778232876) (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-307914808020256016158711661132911726376752172299602616578704538854463330728321491285977755209180032478843682877990646879901907778232876 : Int) * (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) = (-615829616040512032317423322265823452753504344599205233157409077708926661456642982571955510418360064957687365755981293759803815556465752 : Int) * 1 * 1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) = N3.frac (-615829616040512032317423322265823452753504344599205233157409077708926661456642982571955510418360064957687365755981293759803815556465752) (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485231101579777475263508701385653635952621629483824823554937962776579767342335300450358519384084582016489904195005236740569248520750146764813132663505655823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153618212273 : Int) * (172708010190604858095838843292382178060259493926099512843448514001307904978359318448758401590146927680756694566142241676548202994464321 : Int) * (485231101579777475263508701385653635952621629483824823554937962776579767342335300450358519384084582016489904195005236740569248520750146764813132663505655823 : Int) = (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 945893415503 * 512987080390812292341553216477199355558036476697675790222101335058837253674865853518919988531760555479725318511392112323077136573830939575973441 := rfl
  have hBridge32 : ((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) = N3.frac (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633) (485231101579777475263508701385653635952621629483824823554937962776579767342335300450358519384084582016489904195005236740569248520750146764813132663505655823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945893415503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153618212273 : Int) * (-153618212273 : Int) * (894714353491931000743009 : Int) = (23598555141952487826529 : Int) * 945893415503 * 945893415503 := rfl
  have hBridge37 : (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) = N3.frac (23598555141952487826529) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082E0LogY ^ 2) = (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogY) := pow_two q11EdgeS001G039082E0LogY
  have hBridge39 : (q11EdgeS001G039082E0LogY ^ 2) = N3.frac (23598555141952487826529) (894714353491931000743009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 894714353491931000743009 - (23598555141952487826529 : Int) * 1) * (894714353491931000743009 : Int) = (871115798349978512916480 : Int) * 1 * 894714353491931000743009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2)) = N3.frac (871115798349978512916480) (894714353491931000743009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (485231101579777475263508701385653635952621629483824823554937962776579767342335300450358519384084582016489904195005236740569248520750146764813132663505655823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (894714353491931000743009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (472432879596939914223426437383747097525455016386687266070360817531956264806423169125744986077367242799920417634127592456765883146572627576936581709755842560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (871115798349978512916480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 894714353491931000743009 * (472432879596939914223426437383747097525455016386687266070360817531956264806423169125744986077367242799920417634127592456765883146572627576936581709755842560 : Int) = (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 485231101579777475263508701385653635952621629483824823554937962776579767342335300450358519384084582016489904195005236740569248520750146764813132663505655823 * (871115798349978512916480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))) = N3.frac (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633) (472432879596939914223426437383747097525455016386687266070360817531956264806423169125744986077367242799920417634127592456765883146572627576936581709755842560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (472432879596939914223426437383747097525455016386687266070360817531956264806423169125744986077367242799920417634127592456765883146572627576936581709755842560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * (236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 : Int) = (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 1 * 472432879596939914223426437383747097525455016386687266070360817531956264806423169125744986077367242799920417634127592456765883146572627576936581709755842560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2)))) = N3.frac (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633) (236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G039082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G039082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G039082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792275203231 : Int) * 549755813888 - (396137601615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792275203230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396137601615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (792275203230 : Int) = (1 : Int) * 1099511627776 * (396137601615 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) / q11EdgeS001G039082E0LogDown) = N3.frac (1) (792275203230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-615829616040512032317423322265823452753504344599205233157409077708926661456642982571955510418360064957687365755981293759803815556465752 : Int) * 236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 - (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855) * (1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448 : Int) = (-510913245531954158365318296233995470113503998456155486244545485995049747931195759141521521740531342197780466119715485357730148092826647452766867518780229533 : Int) * 1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 * 236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) = N3.frac (-510913245531954158365318296233995470113503998456155486244545485995049747931195759141521521740531342197780466119715485357730148092826647452766867518780229533) (1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-510913245531954158365318296233995470113503998456155486244545485995049747931195759141521521740531342197780466119715485357730148092826647452766867518780229533 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448) * (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Int) = (1302240079680801616432047340333573526764138335214980016023896948275115696532981494373703409454002551666646833277269713637704024573476564633685142560402898809285563279556799 : Int) * 1559028502669901716937307243366365421834001554076067978032190697855455673861196458114958454055311901239737378192621055107327414383689671003890719642194280448 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogK : Rat) * L2.lo)) = N3.frac (1302240079680801616432047340333573526764138335214980016023896948275115696532981494373703409454002551666646833277269713637704024573476564633685142560402898809285563279556799) (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-615829616040512032317423322265823452753504344599205233157409077708926661456642982571955510418360064957687365755981293759803815556465752 : Int) * 236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 + (26531095770707784281231614006887947633103026323403109138906763641199330346598515252728973208767371481721261483127464520580049253520314307302811633 : Int) * 1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855) * (1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320 : Int) = (-364938032272674067279982531229812975158987921213711099125446032401057477048117570404586514574649211315750830400710595557462583157978569504499084758845082841 : Int) * 1879176030217885648103264799763463384220276350580839606307459920319054915994869844503186681426942193037147114026889246124984375144906855 * 236216439798469957111713218691873548762727508193343633035180408765978132403211584562872493038683621399960208817063796228382941573286313788468290854877921280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) = N3.frac (-364938032272674067279982531229812975158987921213711099125446032401057477048117570404586514574649211315750830400710595557462583157978569504499084758845082841) (1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792275203230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-364938032272674067279982531229812975158987921213711099125446032401057477048117570404586514574649211315750830400710595557462583157978569504499084758845082841 : Int) * 792275203230 + (1 : Int) * 1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320) * (7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240 : Int) = (-2554566225898879538122437198547285828937068361232380504531590342052126690509575929365651057826378027809708475866457364918529102690418790956931008683263433199 : Int) * 1113591787621358369240933745261689587024286824340048555737279069896754052757997470082113181468079929456955270137586467933805295988349765002779085458710200320 * 792275203230 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) / q11EdgeS001G039082E0LogDown)) = N3.frac (-2554566225898879538122437198547285828937068361232380504531590342052126690509575929365651057826378027809708475866457364918529102690418790956931008683263433199) (7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2554566225898879538122437198547285828937068361232380504531590342052126690509575929365651057826378027809708475866457364918529102690418790956931008683263433199 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240) * (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Int) = (1302240079848733292698482935861483763827022784191391111454142072256044410218673874020938172216472475644586270336953488622895150295084131670648914392525039648963217621696321 : Int) * 7795142513349508584686536216831827109170007770380339890160953489277278369305982290574792270276559506198686890963105275536637071918448355019453598210971402240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) / q11EdgeS001G039082E0LogDown)) + ((q11EdgeS001G039082E0LogK : Rat) * L2.hi)) = N3.frac (1302240079848733292698482935861483763827022784191391111454142072256044410218673874020938172216472475644586270336953488622895150295084131670648914392525039648963217621696321) (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926046367277 : Int) * 743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 ≤ (1302240079680801616432047340333573526764138335214980016023896948275115696532981494373703409454002551666646833277269713637704024573476564633685142560402898809285563279556799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569958902261505493335486961960175148288475769611869702896160010592675729850547941944761783036468755102545277455266443789331401147771385234561812498133865122549012338049024 rfl
  have hInt115 : (1302240079680801616432047340333573526764138335214980016023896948275115696532981494373703409454002551666646833277269713637704024573476564633685142560402898809285563279556799 : Int) * 1099511627776 < ((1926046367277 : Int)+1) * 743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173443818509283518113042874392347426057113655511377433235217542324545183970289297375496574037940682668173000567795811644384139921111400087575409621290134877450987661950975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogK : Rat) * L2.lo))) = N3.frac (1926046367277) 1099511627776 := root129_rdn_cert (1926046367277 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926046367527 : Int)-1) * 743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 < (1302240079848733292698482935861483763827022784191391111454142072256044410218673874020938172216472475644586270336953488622895150295084131670648914392525039648963217621696321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105512157195909555012088502808179904087289476979424137141012498978144975992142013376927426735682306031700747496769777428760323287035767899666383845463037981849277060612095 rfl
  have hInt119 : (1302240079848733292698482935861483763827022784191391111454142072256044410218673874020938172216472475644586270336953488622895150295084131670648914392525039648963217621696321 : Int) * 1099511627776 ≤ (1926046367527 : Int) * 743402720770789011448529836352522574345589425123247136131377552917220913820837239320258357074409437770718278023062255433715541068882785322137222119424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637890563574879456436441333544342670258299948143822998990365053939075937828695225943330930338727131739017530526292478004955217781847017422470838273960962018150722939387904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) / q11EdgeS001G039082E0LogDown)) + ((q11EdgeS001G039082E0LogK : Rat) * L2.hi))) = N3.frac (1926046367527) 1099511627776 := root129_rup_cert (1926046367527 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082E0LogPositive.lo = N3.frac (1926046367277) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082E0LogPositive.hi = N3.frac (1926046367527) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926046367277 : Int) * 1099511627776 = (1926046367277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogK : Rat) * L2.lo))) = q11EdgeS001G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926046367527 : Int) * 1099511627776 = (1926046367527 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082E0LogY * q11EdgeS001G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E0LogY) * q11EdgeS001G039082E0LogP6) / ((1 : Rat) - (q11EdgeS001G039082E0LogY ^ 2))))) + ((q11EdgeS001G039082E0LogUp - q11EdgeS001G039082E0LogDown) / q11EdgeS001G039082E0LogDown)) + ((q11EdgeS001G039082E0LogK : Rat) * L2.hi))) = q11EdgeS001G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082E0LogValue : QI := ⟨((1926046367277 : Rat) / 1099511627776), ((1926046367527 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082E0LogValue_exact : logI q11EdgeS001G039082E0LogArgument = q11EdgeS001G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082E0LogArgument q11EdgeS001G039082E0LogK q11EdgeS001G039082E0LogPositive q11EdgeS001G039082E0LogValue q11EdgeS001G039082E0LogK_exact q11EdgeS001G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0LogArgument = N3.frac (145190327439892931995198543277646559642344721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (145190327439892931995198543277646559642344721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145190327439892931995198543277646559642344720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082E0LogPositive.lo = N3.frac (1926046367277) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082E0LogPositive.hi = N3.frac (1926046367527) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082E0LogValue.lo = N3.frac (1926046367277) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082E0LogValue.hi = N3.frac (1926046367527) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1926046367277 : Int) * 1099511627776 = (1926046367277 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082E0LogPositive.lo = q11EdgeS001G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926046367527 : Int) * 1099511627776 = (1926046367527 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082E0LogPositive.hi = q11EdgeS001G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082E0AtanMagnitude : Rat := ((12029200815902802915689 : Rat) / 699038747550000000000)
def q11EdgeS001G039082E0AtanReduced : Rat := ((699038747550000000000 : Rat) / 12029200815902802915689)
def q11EdgeS001G039082E0AtanRatio : Rat := ((699038747550000000000 : Rat) / 12029200815902802915689)
def q11EdgeS001G039082E0AtanDown : Rat := ((63894621343 : Rat) / 1099511627776)
def q11EdgeS001G039082E0AtanUp : Rat := ((1996706917 : Rat) / 34359738368)
def q11EdgeS001G039082E0AtanIndex : Nat := 0
theorem q11EdgeS001G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082E0AtanArgument = q11EdgeS001G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082E0AtanArgument = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (12029200815902802915689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029200815902802915689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082E0AtanMagnitude = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029200815902802915689 : Int) * 699038747550000000000 = (12029200815902802915689 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082E0AtanArgument = q11EdgeS001G039082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082E0AtanMagnitude = q11EdgeS001G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G039082E0AtanMagnitude = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (12029200815902802915689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11330162068352802915688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (12029200815902802915689 : Int) = (699038747550000000000 : Int) * 1 * (12029200815902802915689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082E0AtanMagnitude) = N3.frac (699038747550000000000) (12029200815902802915689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082E0AtanReduced = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hInt14 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 12029200815902802915689 = (699038747550000000000 : Int) * 12029200815902802915689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082E0AtanMagnitude) = q11EdgeS001G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082E0AtanIndex_exact : atIdx q11EdgeS001G039082E0AtanReduced = q11EdgeS001G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G039082E0AtanReduced = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12029200815902802915689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12029200815902802915688 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (699038747550000000000 : Int) * 8 < (1 : Int) * 12029200815902802915689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6436890835502802915688 rfl
  have hBridge13 : q11EdgeS001G039082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082E0AtanIndex]
theorem q11EdgeS001G039082E0AtanRatio_exact : (q11EdgeS001G039082E0AtanReduced - (q11EdgeS001G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082E0AtanReduced * ((q11EdgeS001G039082E0AtanIndex : Rat) / 4)) = q11EdgeS001G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G039082E0AtanReduced = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 1 - (0 : Int) * 12029200815902802915689) * (12029200815902802915689 : Int) = (699038747550000000000 : Int) * 12029200815902802915689 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082E0AtanReduced - ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (699038747550000000000) (12029200815902802915689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12029200815902802915689 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082E0AtanReduced * ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082E0AtanReduced * ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (699038747550000000000 : Int) * 1 * (12029200815902802915689 : Int) = (699038747550000000000 : Int) * 12029200815902802915689 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082E0AtanReduced - ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082E0AtanReduced * ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (699038747550000000000) (12029200815902802915689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082E0AtanRatio = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hInt35 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12029200815902802915689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (699038747550000000000 : Int) * 12029200815902802915689 = (699038747550000000000 : Int) * 12029200815902802915689 := rfl
  have hBridge38 : ((q11EdgeS001G039082E0AtanReduced - ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082E0AtanReduced * ((q11EdgeS001G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082E0AtanDown_exact : rdn q11EdgeS001G039082E0AtanRatio = q11EdgeS001G039082E0AtanDown := by
  have hBridge1 : q11EdgeS001G039082E0AtanRatio = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hInt2 : 0 < (12029200815902802915689 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63894621343 : Int) * 12029200815902802915689 ≤ (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6180586958494991049673 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 < ((63894621343 : Int)+1) * 12029200815902802915689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5848613857407811866015 rfl
  have hBridge5 : (rdn q11EdgeS001G039082E0AtanRatio) = N3.frac (63894621343) 1099511627776 := root129_rdn_cert (63894621343 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63894621343 : Int) * 1099511627776 = (63894621343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082E0AtanRatio) = q11EdgeS001G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082E0AtanUp_exact : rup q11EdgeS001G039082E0AtanRatio = q11EdgeS001G039082E0AtanUp := by
  have hBridge1 : q11EdgeS001G039082E0AtanRatio = N3.frac (699038747550000000000) (12029200815902802915689) := rfl
  have hInt2 : 0 < (12029200815902802915689 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63894621344 : Int)-1) * 12029200815902802915689 < (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6180586958494991049672 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 ≤ (63894621344 : Int) * 12029200815902802915689 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5848613857407811866016 rfl
  have hBridge5 : (rup q11EdgeS001G039082E0AtanRatio) = N3.frac (63894621344) 1099511627776 := root129_rup_cert (63894621344 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082E0AtanUp = N3.frac (1996706917) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63894621344 : Int) * 34359738368 = (1996706917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082E0AtanRatio) = q11EdgeS001G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082E0AtanH0 : Rat := ((1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G039082E0AtanH1 : Rat := ((351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G039082E0AtanH2 : Rat := ((174497039741637132159544051146351516858938072443674499989074804934231565459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G039082E0AtanH3 : Rat := ((144309681155310418832121897953450996094622670863039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082E0AtanH4 : Rat := ((13261441312031832761655095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082E0AtanP1 : Rat := ((4082522636565351123649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082E0AtanP2 : Rat := ((16666991078068506015489776730539186887075201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082E0AtanP3 : Rat := ((68043368359647421100773067885468164025201346716984607360512528449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082E0AtanP4 : Rat := ((277788591596415180381919570210375561481851755399838565332779894918939305555184229190401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082E0AtanP5 : Rat := ((1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082E0AtanP6 : Rat := ((4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082E0AtanH6_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 6 0 = q11EdgeS001G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082E0AtanH5_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 5 1 = q11EdgeS001G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4082522636565351123649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH6)) = q11EdgeS001G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 5 0 q11EdgeS001G039082E0AtanH6 q11EdgeS001G039082E0AtanH5 q11EdgeS001G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f66bb8a71d601a3 : q11EdgeS001G039082E0AtanH4 = N3.frac (13261441312031832761655095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanH4_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 4 2 = q11EdgeS001G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH4 = N3.frac (13261441312031832761655095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f66bb8a71d601a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4082522636565351123649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4082522636565351123649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH5) = N3.frac (-4082522636565351123649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4082522636565351123649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261441312031832761655095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH5)) = N3.frac (13261441312031832761655095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261441312031832761655095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261441312031832761655095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH5)) = q11EdgeS001G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 4 1 q11EdgeS001G039082E0AtanH5 q11EdgeS001G039082E0AtanH4 q11EdgeS001G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a161eeec1b746772 : q11EdgeS001G039082E0AtanH3 = N3.frac (144309681155310418832121897953450996094622670863039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanH3_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 3 3 = q11EdgeS001G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH3 = N3.frac (144309681155310418832121897953450996094622670863039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a161eeec1b746772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH4 = N3.frac (13261441312031832761655095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f66bb8a71d601a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4082522636565351123649 : Int) * (13261441312031832761655095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54140134349852867148985783637288978759235841655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH4) = N3.frac (-54140134349852867148985783637288978759235841655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54140134349852867148985783637288978759235841655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144309681155310418832121897953450996094622670863039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH4)) = N3.frac (144309681155310418832121897953450996094622670863039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144309681155310418832121897953450996094622670863039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144309681155310418832121897953450996094622670863039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH4)) = q11EdgeS001G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 3 2 q11EdgeS001G039082E0AtanH4 q11EdgeS001G039082E0AtanH3 q11EdgeS001G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2a628daca1aedd6 : q11EdgeS001G039082E0AtanH2 = N3.frac (174497039741637132159544051146351516858938072443674499989074804934231565459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanH2_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 2 4 = q11EdgeS001G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH2 = N3.frac (174497039741637132159544051146351516858938072443674499989074804934231565459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2a628daca1aedd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH3 = N3.frac (144309681155310418832121897953450996094622670863039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a161eeec1b746772
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4082522636565351123649 : Int) * (144309681155310418832121897953450996094622670863039 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-84163934284583293840480285439483241596566669402355372992841798747558473 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH3) = N3.frac (-84163934284583293840480285439483241596566669402355372992841798747558473) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-84163934284583293840480285439483241596566669402355372992841798747558473 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174497039741637132159544051146351516858938072443674499989074804934231565459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH3)) = N3.frac (174497039741637132159544051146351516858938072443674499989074804934231565459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174497039741637132159544051146351516858938072443674499989074804934231565459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174497039741637132159544051146351516858938072443674499989074804934231565459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH3)) = q11EdgeS001G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 2 3 q11EdgeS001G039082E0AtanH3 q11EdgeS001G039082E0AtanH2 q11EdgeS001G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a72615c7a357361 : q11EdgeS001G039082E0AtanH1 = N3.frac (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanH1_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 1 5 = q11EdgeS001G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH1 = N3.frac (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a72615c7a357361
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH2 = N3.frac (174497039741637132159544051146351516858938072443674499989074804934231565459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2a628daca1aedd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4082522636565351123649 : Int) * (174497039741637132159544051146351516858938072443674499989074804934231565459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-712388114758877281230820913561341959644653656276445187506317185672516536445566535000609946439891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH2) = N3.frac (-712388114758877281230820913561341959644653656276445187506317185672516536445566535000609946439891) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-712388114758877281230820913561341959644653656276445187506317185672516536445566535000609946439891 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH2)) = N3.frac (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH2)) = q11EdgeS001G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 1 4 q11EdgeS001G039082E0AtanH2 q11EdgeS001G039082E0AtanH1 q11EdgeS001G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_019ffc6c65f73457 : q11EdgeS001G039082E0AtanH0 = N3.frac (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanH0_exact : hsum (-q11EdgeS001G039082E0AtanDown ^ 2) 0 6 = q11EdgeS001G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge8 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (-4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E0AtanH0 = N3.frac (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_019ffc6c65f73457
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E0AtanH1 = N3.frac (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a72615c7a357361
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4082522636565351123649 : Int) * (351725472812191286313947760604414756949801592532571261853755548104993738217360124218788134398095149 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1435927204612421894408996878852549328618796455454678306026939157269410350742357077816267875594011771173324284772366078701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH1) = N3.frac (-1435927204612421894408996878852549328618796455454678306026939157269410350742357077816267875594011771173324284772366078701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1435927204612421894408996878852549328618796455454678306026939157269410350742357077816267875594011771173324284772366078701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH1)) = N3.frac (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082E0AtanDown ^ 2)) * q11EdgeS001G039082E0AtanH1)) = q11EdgeS001G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E0AtanDown ^ 2) 0 5 q11EdgeS001G039082E0AtanH1 q11EdgeS001G039082E0AtanH0 q11EdgeS001G039082E0AtanH1_exact hBridge33
theorem q11EdgeS001G039082E0AtanP0_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_486a4c7703aaf9f2 : q11EdgeS001G039082E0AtanP1 = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP1_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP1 = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_486a4c7703aaf9f2
  have hBridge2 : q11EdgeS001G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP0 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4082522636565351123649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4082522636565351123649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP0 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 0 q11EdgeS001G039082E0AtanP0 q11EdgeS001G039082E0AtanP1 q11EdgeS001G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3042288ba8e7c4b : q11EdgeS001G039082E0AtanP2 = N3.frac (16666991078068506015489776730539186887075201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP2_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP2 = N3.frac (16666991078068506015489776730539186887075201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3042288ba8e7c4b
  have hBridge2 : q11EdgeS001G039082E0AtanP1 = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_486a4c7703aaf9f2
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4082522636565351123649 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16666991078068506015489776730539186887075201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP1 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (16666991078068506015489776730539186887075201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16666991078068506015489776730539186887075201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16666991078068506015489776730539186887075201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP1 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 1 q11EdgeS001G039082E0AtanP1 q11EdgeS001G039082E0AtanP2 q11EdgeS001G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd9df53d63bf7cf8 : q11EdgeS001G039082E0AtanP3 = N3.frac (68043368359647421100773067885468164025201346716984607360512528449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP3_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP3 = N3.frac (68043368359647421100773067885468164025201346716984607360512528449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd9df53d63bf7cf8
  have hBridge2 : q11EdgeS001G039082E0AtanP2 = N3.frac (16666991078068506015489776730539186887075201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3042288ba8e7c4b
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16666991078068506015489776730539186887075201 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (68043368359647421100773067885468164025201346716984607360512528449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP2 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (68043368359647421100773067885468164025201346716984607360512528449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68043368359647421100773067885468164025201346716984607360512528449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (68043368359647421100773067885468164025201346716984607360512528449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP2 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 2 q11EdgeS001G039082E0AtanP2 q11EdgeS001G039082E0AtanP3 q11EdgeS001G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_468357076c54ebb8 : q11EdgeS001G039082E0AtanP4 = N3.frac (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP4_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP4 = N3.frac (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_468357076c54ebb8
  have hBridge2 : q11EdgeS001G039082E0AtanP3 = N3.frac (68043368359647421100773067885468164025201346716984607360512528449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd9df53d63bf7cf8
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68043368359647421100773067885468164025201346716984607360512528449 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP3 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP3 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 3 q11EdgeS001G039082E0AtanP3 q11EdgeS001G039082E0AtanP4 q11EdgeS001G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b83b337fc05834fd : q11EdgeS001G039082E0AtanP5 = N3.frac (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP5_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP5 = N3.frac (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b83b337fc05834fd
  have hBridge2 : q11EdgeS001G039082E0AtanP4 = N3.frac (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_468357076c54ebb8
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277788591596415180381919570210375561481851755399838565332779894918939305555184229190401 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP4 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP4 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 4 q11EdgeS001G039082E0AtanP4 q11EdgeS001G039082E0AtanP5 q11EdgeS001G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17864796d9fd24be : q11EdgeS001G039082E0AtanP6 = N3.frac (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanP6_exact : (q11EdgeS001G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G039082E0AtanP6 = N3.frac (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17864796d9fd24be
  have hBridge2 : q11EdgeS001G039082E0AtanP5 = N3.frac (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b83b337fc05834fd
  have hBridge3 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63894621343 : Int) * (63894621343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4082522636565351123649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E0AtanDown ^ 2) = (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanDown) := pow_two q11EdgeS001G039082E0AtanDown
  have hBridge10 : (q11EdgeS001G039082E0AtanDown ^ 2) = N3.frac (4082522636565351123649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1134078213371972442759116251464488761792848465618230347153380629996362311244378644986879188167033150914893249 : Int) * (4082522636565351123649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E0AtanP5 * (q11EdgeS001G039082E0AtanDown ^ 2)) = N3.frac (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E0AtanP5 * (q11EdgeS001G039082E0AtanDown ^ 2)) = q11EdgeS001G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E0AtanDown ^ 2) 5 q11EdgeS001G039082E0AtanP5 q11EdgeS001G039082E0AtanP6 q11EdgeS001G039082E0AtanP5_exact hBridge19
def q11EdgeS001G039082E0AtanSeries : QI := ⟨((1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Rat) / (6435 * 2 ^ 520)), ((1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082E0AtanShifted : QI := ⟨((1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Rat) / (6435 * 2 ^ 520)), ((1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G039082E0AtanPositive : QI := ⟨((637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Rat) / (122737884521484375 * 2 ^ 520)), ((637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G039082E0AtanValue : QI := ⟨((1663285983149 : Rat) / 1099511627776), ((1663285983151 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_deeffa1dd11961a3 : q11EdgeS001G039082E0AtanSeries.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ea43b687f24ca38 : q11EdgeS001G039082E0AtanSeries.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanSeries_exact : atser q11EdgeS001G039082E0AtanRatio = q11EdgeS001G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082E0AtanRatio q11EdgeS001G039082E0AtanDown q11EdgeS001G039082E0AtanUp q11EdgeS001G039082E0AtanH0 q11EdgeS001G039082E0AtanP6 q11EdgeS001G039082E0AtanSeries
    q11EdgeS001G039082E0AtanDown_exact q11EdgeS001G039082E0AtanUp_exact q11EdgeS001G039082E0AtanH0_exact q11EdgeS001G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0AtanDown = N3.frac (63894621343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082E0AtanUp = N3.frac (1996706917) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G039082E0AtanH0 = N3.frac (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_019ffc6c65f73457
  have hBridge7 : q11EdgeS001G039082E0AtanP6 = N3.frac (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17864796d9fd24be
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63894621343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63894621343 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (63894621343 : Int) * (1276777762448407329985270993262638328464585570995010960545149442330351162547594034263858181998074214789598745841737643142419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (81579231670803790922834539881757780146403153644147669066167036473045403047198364034974986289019331109193462280465522513734122626048717 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) = N3.frac (81579231670803790922834539881757780146403153644147669066167036473045403047198364034974986289019331109193462280465522513734122626048717) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63894621343 : Int) * (4629899977726667777768001389676573226790581367105212706325466656106164821029888093358466343067368397464500895134452254691034345601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) = N3.frac (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat)) = N3.frac (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((81579231670803790922834539881757780146403153644147669066167036473045403047198364034974986289019331109193462280465522513734122626048717 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) - ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat))) = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((81579231670803790922834539881757780146403153644147669066167036473045403047198364034974986289019331109193462280465522513734122626048717 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (295825705932809571613645722495282435563595859610018841912137952909675800047652063010803440153499436895479005979100377887196234969183692762143 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1282102113645056579574597994464602761539033276164416494079322401425709332658568055284487675421277595837052423276405083851544755072980708827733849455478295351281 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) + ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat))) = N3.frac (1282102113645056579574597994464602761539033276164416494079322401425709332658568055284487675421277595837052423276405083851544755072980708827733849455478295351281) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1996706917 : Int) * 1099511627776 - (63894621343 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082E0AtanUp - q11EdgeS001G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1282102113645056579574597994464602761539033276164416494079322401425709332658568055284487675421277595837052423276405083851544755072980708827733849455478295351281 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) + ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G039082E0AtanUp - q11EdgeS001G039082E0AtanDown)) = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082E0AtanSeries.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deeffa1dd11961a3
  have hBridge52 : q11EdgeS001G039082E0AtanSeries.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea43b687f24ca38
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) - ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat))) = q11EdgeS001G039082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanH0) + ((q11EdgeS001G039082E0AtanDown * q11EdgeS001G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G039082E0AtanUp - q11EdgeS001G039082E0AtanDown)) = q11EdgeS001G039082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eaeaac344c4f6718 : q11EdgeS001G039082E0AtanShifted.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af52c90fd2b5cc12 : q11EdgeS001G039082E0AtanShifted.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanShifted_exact : atanS q11EdgeS001G039082E0AtanReduced = q11EdgeS001G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082E0AtanReduced q11EdgeS001G039082E0AtanRatio q11EdgeS001G039082E0AtanIndex q11EdgeS001G039082E0AtanSeries q11EdgeS001G039082E0AtanShifted
    q11EdgeS001G039082E0AtanIndex_exact q11EdgeS001G039082E0AtanRatio_exact q11EdgeS001G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0AtanSeries.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deeffa1dd11961a3
  have hBridge5 : q11EdgeS001G039082E0AtanSeries.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ea43b687f24ca38
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082E0AtanSeries.lo) = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082E0AtanSeries.hi) = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082E0AtanShifted.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaeaac344c4f6718
  have hBridge17 : q11EdgeS001G039082E0AtanShifted.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af52c90fd2b5cc12
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082E0AtanSeries.lo) = q11EdgeS001G039082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082E0AtanSeries.hi) = q11EdgeS001G039082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1af56304282e7c76 : q11EdgeS001G039082E0AtanPositive.lo = N3.frac (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f81b60095f69c2b : q11EdgeS001G039082E0AtanPositive.hi = N3.frac (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E0AtanPositive_exact : atanP q11EdgeS001G039082E0AtanMagnitude = q11EdgeS001G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082E0AtanMagnitude q11EdgeS001G039082E0AtanReduced q11EdgeS001G039082E0AtanShifted q11EdgeS001G039082E0AtanPositive
    q11EdgeS001G039082E0AtanReduced_exact q11EdgeS001G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0AtanMagnitude = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (12029200815902802915689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11330162068352802915688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082E0AtanShifted.lo = N3.frac (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaeaac344c4f6718
  have hBridge24 : q11EdgeS001G039082E0AtanShifted.hi = N3.frac (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af52c90fd2b5cc12
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1282102113665145031495881404473543339712752301341908723127371490781488007693757322423792867186751765610265994110818570153311006691312916551230069571424272633841 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082E0AtanShifted.hi) = N3.frac (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1282102113645056286707149120983126864029768005834805286119421387507055839641994674705445628245735215141646671311962557327328835763606600503461229963622460829711 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082E0AtanShifted.lo) = N3.frac (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082E0AtanPositive.lo = N3.frac (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af56304282e7c76
  have hBridge46 : q11EdgeS001G039082E0AtanPositive.hi = N3.frac (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f81b60095f69c2b
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082E0AtanShifted.hi) = q11EdgeS001G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082E0AtanShifted.lo) = q11EdgeS001G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082E0AtanValue_exact : atanI q11EdgeS001G039082E0AtanArgument = q11EdgeS001G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082E0AtanArgument q11EdgeS001G039082E0AtanMagnitude q11EdgeS001G039082E0AtanPositive q11EdgeS001G039082E0AtanValue
    q11EdgeS001G039082E0AtanMagnitude_exact q11EdgeS001G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0AtanArgument = N3.frac (12029200815902802915689) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (12029200815902802915689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029200815902802915689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082E0AtanPositive.lo = N3.frac (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1af56304282e7c76
  have hBridge10 : q11EdgeS001G039082E0AtanPositive.hi = N3.frac (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f81b60095f69c2b
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1663285983149 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 398048574830274876457687872103561699910170937992039057436058968506225121375420547874312600198232183890586654261346134700330324131533770573955471792133694308587535535676850176 rfl
  have hInt13 : (637299356534047603792359994310681689523269389870838375532275041782543307704400950687655492051931949167123724899835635790606438913235936848442573441267044961834230237499093651 : Int) * 1099511627776 < ((1663285983149 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23236796405958582213009641878150310980110893333703380970440630567747298221861067339164260684111681134732461985870846438555936785921679512007909708618996891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G039082E0AtanPositive.lo) = N3.frac (1663285983149) 1099511627776 := root129_rdn_cert (1663285983149 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1663285983151 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 398054719021877097082766784107933725689762438893382445353205753093423072436986407586825103439789964534215401375250055609392181145611111065168408057830964323696921888300204031 rfl
  have hInt17 : (637299356534430766193543498717568127120024524922800757856317784390909083648641445961588800937581179021843668919496531385759855076436635021039333992524126056794724940413013357 : Int) * 1099511627776 ≤ (1663285983151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23230652214356361587930729873778285200519392432359993053293845980549347160295207626651757442553900491103714871966925529494079771844339020794973442921726876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G039082E0AtanPositive.hi) = N3.frac (1663285983151) 1099511627776 := root129_rup_cert (1663285983151 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082E0AtanValue.lo = N3.frac (1663285983149) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082E0AtanValue.hi = N3.frac (1663285983151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663285983149 : Int) * 1099511627776 = (1663285983149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082E0AtanPositive.lo) = q11EdgeS001G039082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663285983151 : Int) * 1099511627776 = (1663285983151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082E0AtanPositive.hi) = q11EdgeS001G039082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082E0 : EV := ⟨⟨((-47736627735 : Rat) / 549755813888), ((-95473255169 : Rat) / 1099511627776)⟩, ⟨((1926046367277 : Rat) / 2199023255552), ((1926046367527 : Rat) / 2199023255552)⟩, ⟨((1663285983149 : Rat) / 1099511627776), ((1663285983151 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082E0AtU_exact : edge q11EdgeS001G039082E0U q11EdgeS001G039082Y = q11EdgeS001G039082E0 := by
  refine q11Edge082_exact q11EdgeS001G039082E0U q11EdgeS001G039082Y q11EdgeS001G039082E0LogArgument q11EdgeS001G039082E0AtanArgument q11EdgeS001G039082E0LogValue q11EdgeS001G039082E0AtanValue q11EdgeS001G039082E0
    q11EdgeS001G039082E0LogArgument_exact q11EdgeS001G039082E0AtanArgument_exact q11EdgeS001G039082E0LogValue_exact q11EdgeS001G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E0U = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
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
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (12029200815902802915689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029200815902802915689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082E0LogValue.lo = N3.frac (1926046367277) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082E0LogValue.hi = N3.frac (1926046367527) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1926046367277 : Int) * (2199023255552 : Int) = (1926046367277 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) = N3.frac (1926046367277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1926046367527 : Int) * (2199023255552 : Int) = (1926046367527 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) = N3.frac (1926046367527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082E0AtanValue.lo = N3.frac (1663285983149) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082E0AtanValue.hi = N3.frac (1663285983151) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1926046367277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272976888275 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-272976888275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12029200815902802915689 : Int) * (-272976888275 : Int) * (441443924326460644031887468134400 : Int) = (-131347752286409530991015215905859 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (-131347752286409530991015215905859) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1663285983149 : Int) * (8621951647001184453747802112 : Int) = (1816720860121792757867109375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.lo) = N3.frac (1816720860121792757867109375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131347752286409530991015215905859 : Int) * 8621951647001184453747802112 + (1816720860121792757867109375 : Int) * 441443924326460644031887468134400) * (441443924326460644031887468134400 : Int) = (-38331644248173741788219215905859 : Int) * 441443924326460644031887468134400 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.lo)) = N3.frac (-38331644248173741788219215905859) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1926046367527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272976888025 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-272976888025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12029200815902802915689 : Int) * (-272976888025 : Int) * (441443924326460644031887468134400 : Int) = (-131347752166117522831987186748969 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (-131347752166117522831987186748969) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1663285983151 : Int) * (8621951647001184453747802112 : Int) = (1816720860123977253953203125 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.hi) = N3.frac (1816720860123977253953203125) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441443924326460644031887468134400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131347752166117522831987186748969 : Int) * 8621951647001184453747802112 + (1816720860123977253953203125 : Int) * 441443924326460644031887468134400) * (441443924326460644031887468134400 : Int) = (-38331644127769887429583186748969 : Int) * 441443924326460644031887468134400 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.hi)) = N3.frac (-38331644127769887429583186748969) (441443924326460644031887468134400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441443924326460644031887468134400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-95473255470 : Int) * 441443924326460644031887468134400 ≤ (-38331644248173741788219215905859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259466199731499930513636029628416 rfl
  have hInt80 : (-38331644248173741788219215905859 : Int) * 1099511627776 < ((-95473255470 : Int)+1) * 441443924326460644031887468134400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181977724594960713518251438505983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.lo))) = N3.frac (-95473255470) 1099511627776 := root129_rdn_cert (-95473255470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441443924326460644031887468134400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-95473255169 : Int)-1) * 441443924326460644031887468134400 < (-38331644127769887429583186748969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211726798161639622360516375085055 rfl
  have hInt84 : (-38331644127769887429583186748969 : Int) * 1099511627776 ≤ (-95473255169 : Int) * 441443924326460644031887468134400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229717126164821021671371093049344 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.hi))) = N3.frac (-95473255169) 1099511627776 := root129_rup_cert (-95473255169 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082E0.g.lo = N3.frac (-47736627735) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-95473255470 : Int) * 549755813888 = (-47736627735 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.lo))) = q11EdgeS001G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082E0.g.hi = N3.frac (-95473255169) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-95473255169 : Int) * 1099511627776 = (-95473255169 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E0AtanValue.hi))) = q11EdgeS001G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082E0.l.lo = N3.frac (1926046367277) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1926046367277 : Int) * 2199023255552 = (1926046367277 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.lo) = q11EdgeS001G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082E0.l.hi = N3.frac (1926046367527) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1926046367527 : Int) * 2199023255552 = (1926046367527 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E0LogValue.hi) = q11EdgeS001G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082E0.a.lo = N3.frac (1663285983149) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663285983149 : Int) * 1099511627776 = (1663285983149 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082E0AtanValue.lo = q11EdgeS001G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082E0.a.hi = N3.frac (1663285983151) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663285983151 : Int) * 1099511627776 = (1663285983151 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082E0AtanValue.hi = q11EdgeS001G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082E0_exact : edge (q11EdgeS001G039082X) q11EdgeS001G039082Y = q11EdgeS001G039082E0 := by
  rw [q11EdgeS001G039082E0U_exact]
  exact q11EdgeS001G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
