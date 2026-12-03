/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082E0U : Rat := ((11858612376959494071721 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082E0LogArgument : Rat := ((170895064137693184829861693311859743491901841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082E0AtanArgument : Rat := ((11858612376959494071721 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082E0U_exact : q11EdgeS004G028082X = q11EdgeS004G028082E0U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082E0U = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11858612376959494071721 : Int) * 6154378315848907645000 = (11858612376959494071721 : Int) * 6154378315848907645000 := rfl
  have hBridge6 : q11EdgeS004G028082X = q11EdgeS004G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G028082E0LogArgument_exact : q11EdgeS004G028082E0U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082E0LogArgument := by
  have hBridge1 : q11EdgeS004G028082E0U = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11858612376959494071721 : Int) * (11858612376959494071721 : Int) * (37876372454591236829372080539739446025000000 : Int) = (140626687506976901924139193311859743491901841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082E0U * q11EdgeS004G028082E0U) = N3.frac (140626687506976901924139193311859743491901841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0U ^ 2) = (q11EdgeS004G028082E0U * q11EdgeS004G028082E0U) := pow_two q11EdgeS004G028082E0U
  have hBridge8 : (q11EdgeS004G028082E0U ^ 2) = N3.frac (140626687506976901924139193311859743491901841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((140626687506976901924139193311859743491901841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082E0U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082E0LogArgument = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 = (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082E0U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082E0AtanArgument_exact : q11EdgeS004G028082E0U / q11EdgeS004G028082Y = q11EdgeS004G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G028082E0U = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11858612376959494071721 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (11858612376959494071721 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082E0U / q11EdgeS004G028082Y) = N3.frac (11858612376959494071721) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082E0AtanArgument = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11858612376959494071721 : Int) * 5501670349150000000000 = (11858612376959494071721 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082E0U / q11EdgeS004G028082Y) = q11EdgeS004G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082E0LogK : Int := 2
def q11EdgeS004G028082E0LogDown : Rat := ((1240226412747 : Rat) / 1099511627776)
def q11EdgeS004G028082E0LogUp : Rat := ((310056603187 : Rat) / 274877906944)
def q11EdgeS004G028082E0LogY : Rat := ((140714784971 : Rat) / 2339738040523)
theorem q11EdgeS004G028082E0LogK_exact : logRed q11EdgeS004G028082E0LogArgument = q11EdgeS004G028082E0LogK := by
  have hBridge1 : q11EdgeS004G028082E0LogArgument = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17004712287409241515088354399062301200060239 : Int) * 170895064137693184829861693311859743491901841 + (76723857346258731156333569450109717976257115 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082E0LogArgument.num = (170895064137693184829861693311859743491901841 : Int) ∧ q11EdgeS004G028082E0LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (-17004712287409241515088354399062301200060239) (76723857346258731156333569450109717976257115) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 170895064137693184829861693311859743491901841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (170895064137693184829861693311859743491901841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 170895064137693184829861693311859743491901841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170895064137693184829861693311859743491901841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082E0LogArgument / pow2z (2 : Int)) = N3.frac (170895064137693184829861693311859743491901841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (170895064137693184829861693311859743491901841 : Int) * 3 ≤ (4 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93336766860380234780368208700251905924294477 rfl
  have hBridge42 : (q11EdgeS004G028082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt45 : (2 : Int) * 151505489818364947317488322158957784100000000 ≤ (170895064137693184829861693311859743491901841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209674212776349659854608435617663662275705523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 170895064137693184829861693311859743491901841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G028082E0LogDown_exact : rdn (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK) = q11EdgeS004G028082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G028082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogArgument = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170895064137693184829861693311859743491901841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK) = N3.frac (170895064137693184829861693311859743491901841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1240226412747 : Int) * 151505489818364947317488322158957784100000000 ≤ (170895064137693184829861693311859743491901841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11064237486677737002516086031701549221135616 rfl
  have hInt18 : (170895064137693184829861693311859743491901841 : Int) * 1099511627776 < ((1240226412747 : Int)+1) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140441252331687210314972236127256234878864383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK)) = N3.frac (1240226412747) 1099511627776 := root129_rdn_cert (1240226412747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082E0LogDown = N3.frac (1240226412747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240226412747 : Int) * 1099511627776 = (1240226412747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK)) = q11EdgeS004G028082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082E0LogUp_exact : rup (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK) = q11EdgeS004G028082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G028082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogArgument = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170895064137693184829861693311859743491901841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (170895064137693184829861693311859743491901841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK) = N3.frac (170895064137693184829861693311859743491901841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1240226412748 : Int)-1) * 151505489818364947317488322158957784100000000 < (170895064137693184829861693311859743491901841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11064237486677737002516086031701549221135615 rfl
  have hInt18 : (170895064137693184829861693311859743491901841 : Int) * 1099511627776 ≤ (1240226412748 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140441252331687210314972236127256234878864384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK)) = N3.frac (1240226412748) 1099511627776 := root129_rup_cert (1240226412748 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082E0LogUp = N3.frac (310056603187) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240226412748 : Int) * 274877906944 = (310056603187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082E0LogArgument / pow2z q11EdgeS004G028082E0LogK)) = q11EdgeS004G028082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082E0LogY_exact : logCoordinate q11EdgeS004G028082E0LogDown = q11EdgeS004G028082E0LogY := by
  have hBridge1 : q11EdgeS004G028082E0LogDown = N3.frac (1240226412747) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1240226412747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (140714784971 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082E0LogDown - (1 : Rat)) = N3.frac (140714784971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1240226412747 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2339738040523 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082E0LogDown + (1 : Rat)) = N3.frac (2339738040523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140714784971 : Int) * 1099511627776 * (2339738040523 : Int) = (140714784971 : Int) * 1099511627776 * (2339738040523 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082E0LogDown - (1 : Rat)) / (q11EdgeS004G028082E0LogDown + (1 : Rat))) = N3.frac (140714784971) (2339738040523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082E0LogDown = ((q11EdgeS004G028082E0LogDown - (1 : Rat)) / (q11EdgeS004G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082E0LogDown = N3.frac (140714784971) (2339738040523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt23 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140714784971 : Int) * 2339738040523 = (140714784971 : Int) * 2339738040523 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082E0LogDown = q11EdgeS004G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082E0LogH0 : Rat := ((17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252 : Rat) / 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785)
def q11EdgeS004G028082E0LogH1 : Rat := ((1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387 : Rat) / 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665)
def q11EdgeS004G028082E0LogH2 : Rat := ((113988328032052004575669599323943026641701374923475389793516251967661679853152 : Rat) / 568468828352148836178523010460442731654837149745880367424928026040395422390385)
def q11EdgeS004G028082E0LogH3 : Rat := ((2975279610198688910260932275904416198033507052436415 : Rat) / 20768358835095059185429736538743140382462094421851813)
def q11EdgeS004G028082E0LogH4 : Rat := ((60396320937359396398486388 : Rat) / 541963035728770351421239371)
def q11EdgeS004G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082E0LogP1 : Rat := ((19800650709434767470841 : Rat) / 5474374098270407590113529)
def q11EdgeS004G028082E0LogP2 : Rat := ((392065768517039560340704989706239479785247281 : Rat) / 29968771767813938218513328338734690306583108833841)
def q11EdgeS004G028082E0LogP3 : Rat := ((7763157337532006691622714788848759373771038420456267735184142033321 : Rat) / 164060267922698076819198560017443789799375800792461866500700729015987134889)
def q11EdgeS004G028082E0LogP4 : Rat := ((153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961 : Rat) / 898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281)
def q11EdgeS004G028082E0LogP5 : Rat := ((3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201 : Rat) / 4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649)
def q11EdgeS004G028082E0LogP6 : Rat := ((60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041 : Rat) / 26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321)
theorem q11EdgeS004G028082E0LogH6_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 6 0 = q11EdgeS004G028082E0LogH6 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082E0LogH5_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 5 1 = q11EdgeS004G028082E0LogH5 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5474374098270407590113529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH6)) = q11EdgeS004G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 5 0 q11EdgeS004G028082E0LogH6 q11EdgeS004G028082E0LogH5 q11EdgeS004G028082E0LogH6_exact hBridge32
theorem q11EdgeS004G028082E0LogH4_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 4 2 = q11EdgeS004G028082E0LogH4 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH4 = N3.frac (60396320937359396398486388) (541963035728770351421239371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60218115080974483491248819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (1 : Int) * (60218115080974483491248819 : Int) = (19800650709434767470841 : Int) * 5474374098270407590113529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH5) = N3.frac (19800650709434767470841) (60218115080974483491248819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60218115080974483491248819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (541963035728770351421239371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60218115080974483491248819 + (19800650709434767470841 : Int) * 9) * (541963035728770351421239371 : Int) = (60396320937359396398486388 : Int) * 9 * 60218115080974483491248819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH5)) = N3.frac (60396320937359396398486388) (541963035728770351421239371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (541963035728770351421239371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541963035728770351421239371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60396320937359396398486388 : Int) * 541963035728770351421239371 = (60396320937359396398486388 : Int) * 541963035728770351421239371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH5)) = q11EdgeS004G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 4 1 q11EdgeS004G028082E0LogH5 q11EdgeS004G028082E0LogH4 q11EdgeS004G028082E0LogH5_exact hBridge32
theorem q11EdgeS004G028082E0LogH3_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 3 3 = q11EdgeS004G028082E0LogH3 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH3 = N3.frac (2975279610198688910260932275904416198033507052436415) (20768358835095059185429736538743140382462094421851813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH4 = N3.frac (60396320937359396398486388) (541963035728770351421239371) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (541963035728770351421239371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2966908405013579883632819505534734340351727774550259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (60396320937359396398486388 : Int) * (2966908405013579883632819505534734340351727774550259 : Int) = (1195886455015575232587538624240265383111325412308 : Int) * 5474374098270407590113529 * 541963035728770351421239371 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH4) = N3.frac (1195886455015575232587538624240265383111325412308) (2966908405013579883632819505534734340351727774550259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2966908405013579883632819505534734340351727774550259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20768358835095059185429736538743140382462094421851813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2966908405013579883632819505534734340351727774550259 + (1195886455015575232587538624240265383111325412308 : Int) * 7) * (20768358835095059185429736538743140382462094421851813 : Int) = (2975279610198688910260932275904416198033507052436415 : Int) * 7 * 2966908405013579883632819505534734340351727774550259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH4)) = N3.frac (2975279610198688910260932275904416198033507052436415) (20768358835095059185429736538743140382462094421851813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20768358835095059185429736538743140382462094421851813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20768358835095059185429736538743140382462094421851813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2975279610198688910260932275904416198033507052436415 : Int) * 20768358835095059185429736538743140382462094421851813 = (2975279610198688910260932275904416198033507052436415 : Int) * 20768358835095059185429736538743140382462094421851813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH4)) = q11EdgeS004G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 3 2 q11EdgeS004G028082E0LogH4 q11EdgeS004G028082E0LogH3 q11EdgeS004G028082E0LogH4_exact hBridge32
theorem q11EdgeS004G028082E0LogH2_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 2 4 = q11EdgeS004G028082E0LogH2 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH2 = N3.frac (113988328032052004575669599323943026641701374923475389793516251967661679853152) (568468828352148836178523010460442731654837149745880367424928026040395422390385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH3 = N3.frac (2975279610198688910260932275904416198033507052436415) (20768358835095059185429736538743140382462094421851813) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20768358835095059185429736538743140382462094421851813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113693765670429767235704602092088546330967429949176073484985605208079084478077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (2975279610198688910260932275904416198033507052436415 : Int) * (113693765670429767235704602092088546330967429949176073484985605208079084478077 : Int) = (58912472324447467992999446370896062146788994859863261706129351916519075015 : Int) * 5474374098270407590113529 * 20768358835095059185429736538743140382462094421851813 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH3) = N3.frac (58912472324447467992999446370896062146788994859863261706129351916519075015) (113693765670429767235704602092088546330967429949176073484985605208079084478077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113693765670429767235704602092088546330967429949176073484985605208079084478077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (568468828352148836178523010460442731654837149745880367424928026040395422390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113693765670429767235704602092088546330967429949176073484985605208079084478077 + (58912472324447467992999446370896062146788994859863261706129351916519075015 : Int) * 5) * (568468828352148836178523010460442731654837149745880367424928026040395422390385 : Int) = (113988328032052004575669599323943026641701374923475389793516251967661679853152 : Int) * 5 * 113693765670429767235704602092088546330967429949176073484985605208079084478077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH3)) = N3.frac (113988328032052004575669599323943026641701374923475389793516251967661679853152) (568468828352148836178523010460442731654837149745880367424928026040395422390385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568468828352148836178523010460442731654837149745880367424928026040395422390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568468828352148836178523010460442731654837149745880367424928026040395422390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113988328032052004575669599323943026641701374923475389793516251967661679853152 : Int) * 568468828352148836178523010460442731654837149745880367424928026040395422390385 = (113988328032052004575669599323943026641701374923475389793516251967661679853152 : Int) * 568468828352148836178523010460442731654837149745880367424928026040395422390385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH3)) = q11EdgeS004G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 2 3 q11EdgeS004G028082E0LogH3 q11EdgeS004G028082E0LogH2 q11EdgeS004G028082E0LogH3_exact hBridge32
theorem q11EdgeS004G028082E0LogH1_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 1 5 = q11EdgeS004G028082E0LogH1 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH1 = N3.frac (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387) (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH2 = N3.frac (113988328032052004575669599323943026641701374923475389793516251967661679853152) (568468828352148836178523010460442731654837149745880367424928026040395422390385) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568468828352148836178523010460442731654837149745880367424928026040395422390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (113988328032052004575669599323943026641701374923475389793516251967661679853152 : Int) * (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) = (2257043068315133516209993008816126442250732771493378986335710633264936572344655122955276339321940832 : Int) * 5474374098270407590113529 * 568468828352148836178523010460442731654837149745880367424928026040395422390385 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH2) = N3.frac (2257043068315133516209993008816126442250732771493378986335710633264936572344655122955276339321940832) (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 + (2257043068315133516209993008816126442250732771493378986335710633264936572344655122955276339321940832 : Int) * 3) * (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) = (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387 : Int) * 3 * 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH2)) = N3.frac (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387) (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387 : Int) * 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 = (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387 : Int) * 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH2)) = q11EdgeS004G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 1 4 q11EdgeS004G028082E0LogH2 q11EdgeS004G028082E0LogH1 q11EdgeS004G028082E0LogH2_exact hBridge32
theorem q11EdgeS004G028082E0LogH0_exact : hsum (q11EdgeS004G028082E0LogY ^ 2) 0 6 = q11EdgeS004G028082E0LogH0 := by
  have hBridge1 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt2 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge6 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge8 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082E0LogH0 = N3.frac (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252) (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082E0LogH1 = N3.frac (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387) (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665) := rfl
  have hInt19 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19800650709434767470841 : Int) * (1039594052936691765964849195704803148450340671848613243661350235508931452469050692100183975982891280387 : Int) * (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) = (20584638721805071024962983443788517584993220580618308646154362604607063056759026225146854317308692808693646473443528177695467 : Int) * 5474374098270407590113529 * 3112011029605129897345917608087961066024269817231359594025043574626999547690118110931686098930708018665 := rfl
  have hBridge23 : ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH1) = N3.frac (20584638721805071024962983443788517584993220580618308646154362604607063056759026225146854317308692808693646473443528177695467) (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 + (20584638721805071024962983443788517584993220580618308646154362604607063056759026225146854317308692808693646473443528177695467 : Int) * 1) * (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) = (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252 : Int) * 1 * 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH1)) = N3.frac (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252) (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252 : Int) * 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 = (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252 : Int) * 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082E0LogY ^ 2) * q11EdgeS004G028082E0LogH1)) = q11EdgeS004G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 0 5 q11EdgeS004G028082E0LogH1 q11EdgeS004G028082E0LogH0 q11EdgeS004G028082E0LogH1_exact hBridge32
theorem q11EdgeS004G028082E0LogP0_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082E0LogP0 := by
  have hBridge1 : q11EdgeS004G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082E0LogP1_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082E0LogP1 := by
  have hBridge1 : q11EdgeS004G028082E0LogP1 = N3.frac (19800650709434767470841) (5474374098270407590113529) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19800650709434767470841 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 1 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP0 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19800650709434767470841 : Int) * 5474374098270407590113529 = (19800650709434767470841 : Int) * 5474374098270407590113529 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP0 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 0 q11EdgeS004G028082E0LogP0 q11EdgeS004G028082E0LogP1 q11EdgeS004G028082E0LogP0_exact hBridge19
theorem q11EdgeS004G028082E0LogP2_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082E0LogP2 := by
  have hBridge1 : q11EdgeS004G028082E0LogP2 = N3.frac (392065768517039560340704989706239479785247281) (29968771767813938218513328338734690306583108833841) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP1 = N3.frac (19800650709434767470841) (5474374098270407590113529) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29968771767813938218513328338734690306583108833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19800650709434767470841 : Int) * (19800650709434767470841 : Int) * (29968771767813938218513328338734690306583108833841 : Int) = (392065768517039560340704989706239479785247281 : Int) * 5474374098270407590113529 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP1 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (392065768517039560340704989706239479785247281) (29968771767813938218513328338734690306583108833841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29968771767813938218513328338734690306583108833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29968771767813938218513328338734690306583108833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392065768517039560340704989706239479785247281 : Int) * 29968771767813938218513328338734690306583108833841 = (392065768517039560340704989706239479785247281 : Int) * 29968771767813938218513328338734690306583108833841 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP1 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 1 q11EdgeS004G028082E0LogP1 q11EdgeS004G028082E0LogP2 q11EdgeS004G028082E0LogP1_exact hBridge19
theorem q11EdgeS004G028082E0LogP3_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082E0LogP3 := by
  have hBridge1 : q11EdgeS004G028082E0LogP3 = N3.frac (7763157337532006691622714788848759373771038420456267735184142033321) (164060267922698076819198560017443789799375800792461866500700729015987134889) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP2 = N3.frac (392065768517039560340704989706239479785247281) (29968771767813938218513328338734690306583108833841) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (29968771767813938218513328338734690306583108833841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164060267922698076819198560017443789799375800792461866500700729015987134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392065768517039560340704989706239479785247281 : Int) * (19800650709434767470841 : Int) * (164060267922698076819198560017443789799375800792461866500700729015987134889 : Int) = (7763157337532006691622714788848759373771038420456267735184142033321 : Int) * 29968771767813938218513328338734690306583108833841 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP2 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (7763157337532006691622714788848759373771038420456267735184142033321) (164060267922698076819198560017443789799375800792461866500700729015987134889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164060267922698076819198560017443789799375800792461866500700729015987134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164060267922698076819198560017443789799375800792461866500700729015987134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7763157337532006691622714788848759373771038420456267735184142033321 : Int) * 164060267922698076819198560017443789799375800792461866500700729015987134889 = (7763157337532006691622714788848759373771038420456267735184142033321 : Int) * 164060267922698076819198560017443789799375800792461866500700729015987134889 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP2 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 2 q11EdgeS004G028082E0LogP2 q11EdgeS004G028082E0LogP3 q11EdgeS004G028082E0LogP2_exact hBridge19
theorem q11EdgeS004G028082E0LogP4_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082E0LogP4 := by
  have hBridge1 : q11EdgeS004G028082E0LogP4 = N3.frac (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961) (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP3 = N3.frac (7763157337532006691622714788848759373771038420456267735184142033321) (164060267922698076819198560017443789799375800792461866500700729015987134889) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (164060267922698076819198560017443789799375800792461866500700729015987134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7763157337532006691622714788848759373771038420456267735184142033321 : Int) * (19800650709434767470841 : Int) * (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 : Int) = (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961 : Int) * 164060267922698076819198560017443789799375800792461866500700729015987134889 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP3 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961) (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961 : Int) * 898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 = (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961 : Int) * 898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP3 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 3 q11EdgeS004G028082E0LogP3 q11EdgeS004G028082E0LogP4 q11EdgeS004G028082E0LogP3_exact hBridge19
theorem q11EdgeS004G028082E0LogP5_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082E0LogP5 := by
  have hBridge1 : q11EdgeS004G028082E0LogP5 = N3.frac (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201) (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP4 = N3.frac (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961) (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153715566842856848890051593858527268118963970366668663200843717278106520855826490317892961 : Int) * (19800650709434767470841 : Int) * (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 : Int) = (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201 : Int) * 898127281271321759695791517485703049357653626906597285432913008550360619823987910802795410946813281 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP4 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201) (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201 : Int) * 4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 = (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201 : Int) * 4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP4 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 4 q11EdgeS004G028082E0LogP4 q11EdgeS004G028082E0LogP5 q11EdgeS004G028082E0LogP4_exact hBridge19
theorem q11EdgeS004G028082E0LogP6_exact : (q11EdgeS004G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082E0LogP6 := by
  have hBridge1 : q11EdgeS004G028082E0LogP6 = N3.frac (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041) (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321) := rfl
  have hBridge2 : q11EdgeS004G028082E0LogP5 = N3.frac (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201) (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649) := rfl
  have hBridge3 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hInt4 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge8 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge10 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge9.trans hBridge8
  have hInt11 : (4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3043668247658180884785465506460370646723469864907347912881388566027416702939751306987846395604999245742126650201 : Int) * (19800650709434767470841 : Int) * (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 : Int) = (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041 : Int) * 4916684725541744785246215188201196864165409889414320591488148876358881902263330327749182269637816677011513495704583554978649 * 5474374098270407590113529 := rfl
  have hBridge15 : (q11EdgeS004G028082E0LogP5 * (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041) (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041 : Int) * 26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 = (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041 : Int) * 26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 := rfl
  have hBridge19 : (q11EdgeS004G028082E0LogP5 * (q11EdgeS004G028082E0LogY ^ 2)) = q11EdgeS004G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0LogY ^ 2) 5 q11EdgeS004G028082E0LogP5 q11EdgeS004G028082E0LogP6 q11EdgeS004G028082E0LogP5_exact hBridge19
def q11EdgeS004G028082E0LogPositive : QI := ⟨((1656658588101 : Rat) / 1099511627776), ((1656658588103 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082E0LogPositive_exact : logPos q11EdgeS004G028082E0LogArgument q11EdgeS004G028082E0LogK = q11EdgeS004G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082E0LogArgument q11EdgeS004G028082E0LogK q11EdgeS004G028082E0LogDown q11EdgeS004G028082E0LogUp q11EdgeS004G028082E0LogY q11EdgeS004G028082E0LogH0 q11EdgeS004G028082E0LogP6 q11EdgeS004G028082E0LogPositive
    q11EdgeS004G028082E0LogDown_exact q11EdgeS004G028082E0LogUp_exact q11EdgeS004G028082E0LogY_exact q11EdgeS004G028082E0LogH0_exact q11EdgeS004G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0LogDown = N3.frac (1240226412747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082E0LogUp = N3.frac (310056603187) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G028082E0LogY = N3.frac (140714784971) (2339738040523) := rfl
  have hBridge7 : q11EdgeS004G028082E0LogH0 = N3.frac (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252) (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785) := rfl
  have hBridge8 : q11EdgeS004G028082E0LogP6 = N3.frac (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041) (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1240226412747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1240226412746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2339738040523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339738040522 rfl
  have hInt15 : (0 : Int) * 2339738040523 ≤ (140714784971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140714784971 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140714784971 : Int) * (17056897212723950751903098610560935651918138487401239158152590219188132854399198611876063418612343478653587909089825546178714252 : Int) * (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) = (2400157623560899975235638290013690929952228560949264560738386794299735872801763684064861950851995071805133751225220298054440406707433106692 : Int) * 2339738040523 * 17036312574002145680878135627117147134333145266820620849506435856583525791342439585650916564295034785844894262616382018001018785 := rfl
  have hBridge21 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0) = N3.frac (2400157623560899975235638290013690929952228560949264560738386794299735872801763684064861950851995071805133751225220298054440406707433106692) (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2400157623560899975235638290013690929952228560949264560738386794299735872801763684064861950851995071805133751225220298054440406707433106692 : Int) * (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) = (4800315247121799950471276580027381859904457121898529121476773588599471745603527368129723901703990143610267502450440596108880813414866213384 : Int) * 1 * 39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) = N3.frac (4800315247121799950471276580027381859904457121898529121476773588599471745603527368129723901703990143610267502450440596108880813414866213384) (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (62975854494001854415352593256080873701407764913367323594550236716524177394182826219457521869822985791725126379136433912244634003933287739322112142951892975973883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140714784971 : Int) * (60266611847277034872090980617750650581568482599789211167185984335695563164174344795594492072859852946490888747597242684305592274289041 : Int) * (62975854494001854415352593256080873701407764913367323594550236716524177394182826219457521869822985791725126379136433912244634003933287739322112142951892975973883 : Int) = (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 2339738040523 * 26915771510867475538060193930802352675173043929418620564661289244673870891639814405517764260368735588686790623044809929402266935342856643959081042321 := rfl
  have hBridge31 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) = N3.frac (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811) (62975854494001854415352593256080873701407764913367323594550236716524177394182826219457521869822985791725126379136433912244634003933287739322112142951892975973883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2339738040523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (140714784971 : Int) * (140714784971 : Int) * (5474374098270407590113529 : Int) = (19800650709434767470841 : Int) * 2339738040523 * 2339738040523 := rfl
  have hBridge36 : (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) = N3.frac (19800650709434767470841) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082E0LogY ^ 2) = (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogY) := pow_two q11EdgeS004G028082E0LogY
  have hBridge38 : (q11EdgeS004G028082E0LogY ^ 2) = N3.frac (19800650709434767470841) (5474374098270407590113529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5474374098270407590113529 - (19800650709434767470841 : Int) * 1) * (5474374098270407590113529 : Int) = (5454573447560972822642688 : Int) * 1 * 5474374098270407590113529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2)) = N3.frac (5454573447560972822642688) (5474374098270407590113529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (62975854494001854415352593256080873701407764913367323594550236716524177394182826219457521869822985791725126379136433912244634003933287739322112142951892975973883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5474374098270407590113529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62748072673545359084565690816727159560056687166180482631711526176159073545394652371396110507054240740877430477368839351079733770967943141564155663414337288011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5454573447560972822642688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 5474374098270407590113529 * (62748072673545359084565690816727159560056687166180482631711526176159073545394652371396110507054240740877430477368839351079733770967943141564155663414337288011776 : Int) = (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 62975854494001854415352593256080873701407764913367323594550236716524177394182826219457521869822985791725126379136433912244634003933287739322112142951892975973883 * (5454573447560972822642688 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))) = N3.frac (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811) (62748072673545359084565690816727159560056687166180482631711526176159073545394652371396110507054240740877430477368839351079733770967943141564155663414337288011776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (62748072673545359084565690816727159560056687166180482631711526176159073545394652371396110507054240740877430477368839351079733770967943141564155663414337288011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * (31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 : Int) = (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 1 * 62748072673545359084565690816727159560056687166180482631711526176159073545394652371396110507054240740877430477368839351079733770967943141564155663414337288011776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2)))) = N3.frac (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811) (31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G028082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G028082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((310056603187 : Int) * 1099511627776 - (1240226412747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1240226412747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1240226412747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1240226412747 : Int) = (1 : Int) * 1099511627776 * (1240226412747 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) / q11EdgeS004G028082E0LogDown) = N3.frac (1) (1240226412747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4800315247121799950471276580027381859904457121898529121476773588599471745603527368129723901703990143610267502450440596108880813414866213384 : Int) * 31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 - (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555) * (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) = (623420763973157162124860300484431708781191649119895741035448153010418728842791385224443075013500638240802566403226765078439109997845349096346290255293919146472761 : Int) * 39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 * 31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) = N3.frac (623420763973157162124860300484431708781191649119895741035448153010418728842791385224443075013500638240802566403226765078439109997845349096346290255293919146472761) (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((623420763973157162124860300484431708781191649119895741035448153010418728842791385224443075013500638240802566403226765078439109997845349096346290255293919146472761 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) * (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Int) = (743853851103545396178744347157332849401889614450740846010590360068728970099296012703819862742558370501529336289840963456135135700051907637791006064223701819568155021594686690793 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogK : Rat) * L2.lo)) = N3.frac (743853851103545396178744347157332849401889614450740846010590360068728970099296012703819862742558370501529336289840963456135135700051907637791006064223701819568155021594686690793) (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4800315247121799950471276580027381859904457121898529121476773588599471745603527368129723901703990143610267502450440596108880813414866213384 : Int) * 31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 + (8480403327020309053892750826775311542280765124940093899316287716962375450365541298666891900144438272384146179128829497234564253329381256216802811 : Int) * 39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555) * (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) = (623420763973159960657958217186419493388964484972704693687939383241405503217737982808341695642129198315129614067856651846678222511579436502549888951108470691400391 : Int) * 39860508599633126767375396722144509619458517964882391432554507902760325684318192553821383549642628034690855839018178634037316205433614224555 * 31374036336772679542282845408363579780028343583090241315855763088079536772697326185698055253527120370438715238684419675539866885483971570782077831707168644005888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) = N3.frac (623420763973159960657958217186419493388964484972704693687939383241405503217737982808341695642129198315129614067856651846678222511579436502549888951108470691400391) (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1240226412747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((623420763973159960657958217186419493388964484972704693687939383241405503217737982808341695642129198315129614067856651846678222511579436502549888951108470691400391 : Int) * 1240226412747 + (1 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) * (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) = (623420763977333969485992680566268015230985331121008705631870466766015751170310426771842323928946565164255708815809169437202168397633256858717768645579641742756551 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 * 1240226412747 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) / q11EdgeS004G028082E0LogDown)) = N3.frac (623420763977333969485992680566268015230985331121008705631870466766015751170310426771842323928946565164255708815809169437202168397633256858717768645579641742756551) (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((623420763977333969485992680566268015230985331121008705631870466766015751170310426771842323928946565164255708815809169437202168397633256858717768645579641742756551 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520) * (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Int) = (743853851103943727570220578930039004291830545864951446474822963822583416697516021874968687057671060908780074495392716889458789343522077301725678845452285462016759193773276097047 : Int) * 5176715995567492124476669492379990663704676691209889817116200909533123567495058820640179116831974861122388014382929246464078036104855309179042842231682826260971520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) / q11EdgeS004G028082E0LogDown)) + ((q11EdgeS004G028082E0LogK : Rat) * L2.hi)) = N3.frac (743853851103943727570220578930039004291830545864951446474822963822583416697516021874968687057671060908780074495392716889458789343522077301725678845452285462016759193773276097047) (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1656658588101 : Int) * 493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 ≤ (743853851103545396178744347157332849401889614450740846010590360068728970099296012703819862742558370501529336289840963456135135700051907637791006064223701819568155021594686690793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216169647139501218621926115892936029894208073472949023751563564145549456093573066839379246344530039629993430192442209257702035152953242540082508145172907214682394706534222266368 rfl
  have hInt114 : (743853851103545396178744347157332849401889614450740846010590360068728970099296012703819862742558370501529336289840963456135135700051907637791006064223701819568155021594686690793 : Int) * 1099511627776 < ((1656658588101 : Int)+1) * 493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277520461690711577062570715274284149063223404189126955206204009166554155613643083505486468380199008252314386730978624946406969449942046802706459200225311537317605293465777733631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogK : Rat) * L2.lo))) = N3.frac (1656658588101) 1099511627776 := root129_rdn_cert (1656658588101 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1656658588103 : Int)-1) * 493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 < (743853851103943727570220578930039004291830545864951446474822963822583416697516021874968687057671060908780074495392716889458789343522077301725678845452285462016759193773276097047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160449534945599110960223696298651478665047610313644464885106604217993992329849315152716118170800509111527310953708474429112431041764903811854678647406632233868204952419116777471 rfl
  have hInt118 : (743853851103943727570220578930039004291830545864951446474822963822583416697516021874968687057671060908780074495392716889458789343522077301725678845452285462016759193773276097047 : Int) * 1099511627776 ≤ (1656658588103 : Int) * 493690108830212795684496831167220178957431477662075978957767573312103611707216150344865714724729047882307816923420834204109004602895289342788967345398218752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333240573884613684724273134868568700292383867348431514072660969094109619377366835192149596553928538770780505969712359774996573561130385530934288697991586518131795047580883222528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) / q11EdgeS004G028082E0LogDown)) + ((q11EdgeS004G028082E0LogK : Rat) * L2.hi))) = N3.frac (1656658588103) 1099511627776 := root129_rup_cert (1656658588103 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082E0LogPositive.lo = N3.frac (1656658588101) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G028082E0LogPositive.hi = N3.frac (1656658588103) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1656658588101 : Int) * 1099511627776 = (1656658588101 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogK : Rat) * L2.lo))) = q11EdgeS004G028082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1656658588103 : Int) * 1099511627776 = (1656658588103 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082E0LogY * q11EdgeS004G028082E0LogP6) / ((1 : Rat) - (q11EdgeS004G028082E0LogY ^ 2))))) + ((q11EdgeS004G028082E0LogUp - q11EdgeS004G028082E0LogDown) / q11EdgeS004G028082E0LogDown)) + ((q11EdgeS004G028082E0LogK : Rat) * L2.hi))) = q11EdgeS004G028082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082E0LogValue : QI := ⟨((1656658588101 : Rat) / 1099511627776), ((1656658588103 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082E0LogValue_exact : logI q11EdgeS004G028082E0LogArgument = q11EdgeS004G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082E0LogArgument q11EdgeS004G028082E0LogK q11EdgeS004G028082E0LogPositive q11EdgeS004G028082E0LogValue q11EdgeS004G028082E0LogK_exact q11EdgeS004G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0LogArgument = N3.frac (170895064137693184829861693311859743491901841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (170895064137693184829861693311859743491901841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170895064137693184829861693311859743491901840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082E0LogPositive.lo = N3.frac (1656658588101) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082E0LogPositive.hi = N3.frac (1656658588103) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082E0LogValue.lo = N3.frac (1656658588101) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082E0LogValue.hi = N3.frac (1656658588103) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1656658588101 : Int) * 1099511627776 = (1656658588101 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082E0LogPositive.lo = q11EdgeS004G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1656658588103 : Int) * 1099511627776 = (1656658588103 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082E0LogPositive.hi = q11EdgeS004G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082E0AtanMagnitude : Rat := ((11858612376959494071721 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082E0AtanReduced : Rat := ((5501670349150000000000 : Rat) / 11858612376959494071721)
def q11EdgeS004G028082E0AtanRatio : Rat := ((-855271678659494071721 : Rat) / 29218895103068988143442)
def q11EdgeS004G028082E0AtanDown : Rat := ((-251437563 : Rat) / 8589934592)
def q11EdgeS004G028082E0AtanUp : Rat := ((-32184008063 : Rat) / 1099511627776)
def q11EdgeS004G028082E0AtanIndex : Nat := 2
theorem q11EdgeS004G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082E0AtanArgument = q11EdgeS004G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082E0AtanArgument = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (11858612376959494071721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11858612376959494071721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082E0AtanMagnitude = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11858612376959494071721 : Int) * 5501670349150000000000 = (11858612376959494071721 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082E0AtanArgument = q11EdgeS004G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082E0AtanMagnitude = q11EdgeS004G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G028082E0AtanMagnitude = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (11858612376959494071721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356942027809494071720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (11858612376959494071721 : Int) = (5501670349150000000000 : Int) * 1 * (11858612376959494071721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082E0AtanMagnitude) = N3.frac (5501670349150000000000) (11858612376959494071721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082E0AtanReduced = N3.frac (5501670349150000000000) (11858612376959494071721) := rfl
  have hInt14 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 11858612376959494071721 = (5501670349150000000000 : Int) * 11858612376959494071721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082E0AtanMagnitude) = q11EdgeS004G028082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082E0AtanIndex_exact : atIdx q11EdgeS004G028082E0AtanReduced = q11EdgeS004G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G028082E0AtanReduced = N3.frac (5501670349150000000000) (11858612376959494071721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11858612376959494071721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11858612376959494071720 rfl
  have hInt12 : (1 : Int) * 11858612376959494071721 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32154750416240505928279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11858612376959494071721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11858612376959494071720 rfl
  have hInt24 : (3 : Int) * 11858612376959494071721 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8437525662321517784837 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11858612376959494071721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11858612376959494071720 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5501670349150000000000 : Int) * 8 < (5 : Int) * 11858612376959494071721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15279699091597470358604 rfl
  have hBridge37 : q11EdgeS004G028082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G028082E0AtanIndex]
theorem q11EdgeS004G028082E0AtanRatio_exact : (q11EdgeS004G028082E0AtanReduced - (q11EdgeS004G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082E0AtanReduced * ((q11EdgeS004G028082E0AtanIndex : Rat) / 4)) = q11EdgeS004G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G028082E0AtanReduced = N3.frac (5501670349150000000000) (11858612376959494071721) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G028082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23717224753918988143442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 2 - (1 : Int) * 11858612376959494071721) * (23717224753918988143442 : Int) = (-855271678659494071721 : Int) * 11858612376959494071721 * 2 := rfl
  have hBridge16 : (q11EdgeS004G028082E0AtanReduced - ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-855271678659494071721) (23717224753918988143442) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (11858612376959494071721 : Int) = (2750835174575000000000 : Int) * 11858612376959494071721 * 2 := rfl
  have hBridge22 : (q11EdgeS004G028082E0AtanReduced * ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2750835174575000000000) (11858612376959494071721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11858612376959494071721 + (2750835174575000000000 : Int) * 1) * (11858612376959494071721 : Int) = (14609447551534494071721 : Int) * 1 * 11858612376959494071721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082E0AtanReduced * ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14609447551534494071721) (11858612376959494071721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23717224753918988143442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11858612376959494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29218895103068988143442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14609447551534494071721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-855271678659494071721 : Int) * 11858612376959494071721 * (29218895103068988143442 : Int) = (-855271678659494071721 : Int) * 23717224753918988143442 * (14609447551534494071721 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082E0AtanReduced - ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082E0AtanReduced * ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-855271678659494071721) (29218895103068988143442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082E0AtanRatio = N3.frac (-855271678659494071721) (29218895103068988143442) := rfl
  have hInt35 : (29218895103068988143442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29218895103068988143442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-855271678659494071721 : Int) * 29218895103068988143442 = (-855271678659494071721 : Int) * 29218895103068988143442 := rfl
  have hBridge38 : ((q11EdgeS004G028082E0AtanReduced - ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082E0AtanReduced * ((q11EdgeS004G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082E0AtanDown_exact : rdn q11EdgeS004G028082E0AtanRatio = q11EdgeS004G028082E0AtanDown := by
  have hBridge1 : q11EdgeS004G028082E0AtanRatio = N3.frac (-855271678659494071721) (29218895103068988143442) := rfl
  have hInt2 : 0 < (29218895103068988143442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32184008064 : Int) * 29218895103068988143442 ≤ (-855271678659494071721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24730097122278916993792 rfl
  have hInt4 : (-855271678659494071721 : Int) * 1099511627776 < ((-32184008064 : Int)+1) * 29218895103068988143442 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4488797980790071149649 rfl
  have hBridge5 : (rdn q11EdgeS004G028082E0AtanRatio) = N3.frac (-32184008064) 1099511627776 := root129_rdn_cert (-32184008064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32184008064 : Int) * 8589934592 = (-251437563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082E0AtanRatio) = q11EdgeS004G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082E0AtanUp_exact : rup q11EdgeS004G028082E0AtanRatio = q11EdgeS004G028082E0AtanUp := by
  have hBridge1 : q11EdgeS004G028082E0AtanRatio = N3.frac (-855271678659494071721) (29218895103068988143442) := rfl
  have hInt2 : 0 < (29218895103068988143442 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32184008063 : Int)-1) * 29218895103068988143442 < (-855271678659494071721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24730097122278916993791 rfl
  have hInt4 : (-855271678659494071721 : Int) * 1099511627776 ≤ (-32184008063 : Int) * 29218895103068988143442 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4488797980790071149650 rfl
  have hBridge5 : (rup q11EdgeS004G028082E0AtanRatio) = N3.frac (-32184008063) 1099511627776 := root129_rup_cert (-32184008063 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082E0AtanUp = N3.frac (-32184008063) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32184008063 : Int) * 1099511627776 = (-32184008063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082E0AtanRatio) = q11EdgeS004G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082E0AtanH0 : Rat := ((841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453 : Rat) / (385 * 2 ^ 330))
def q11EdgeS004G028082E0AtanH1 : Rat := ((11406604966223373479348007990278049808813201058094734252609302807173465067789322569 : Rat) / (1155 * 2 ^ 264))
def q11EdgeS004G028082E0AtanH2 : Rat := ((30914638572004358767117311157125067099191047702335658182761413 : Rat) / (385 * 2 ^ 198))
def q11EdgeS004G028082E0AtanH3 : Rat := ((59849813957117316342816261723988016838935 : Rat) / (77 * 2 ^ 132))
def q11EdgeS004G028082E0AtanH4 : Rat := ((811087751610433860383 : Rat) / (99 * 2 ^ 66))
def q11EdgeS004G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082E0AtanP1 : Rat := ((63220848087378969 : Rat) / (1 * 2 ^ 66))
def q11EdgeS004G028082E0AtanP2 : Rat := ((3996875632887449042726508223502961 : Rat) / (1 * 2 ^ 132))
def q11EdgeS004G028082E0AtanP3 : Rat := ((252685867210924089060885872362309962470638300627209 : Rat) / (1 * 2 ^ 198))
def q11EdgeS004G028082E0AtanP4 : Rat := ((15975014824769446331818180921369384819926167446044152333949575767521 : Rat) / (1 * 2 ^ 264))
def q11EdgeS004G028082E0AtanP5 : Rat := ((1009953985430376126736104662841498373918786517058304723550172528682386106361368665849 : Rat) / (1 * 2 ^ 330))
def q11EdgeS004G028082E0AtanP6 : Rat := ((63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS004G028082E0AtanH6_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 6 0 = q11EdgeS004G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082E0AtanH5_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 5 1 = q11EdgeS004G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-63220848087378969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH6)) = q11EdgeS004G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 5 0 q11EdgeS004G028082E0AtanH6 q11EdgeS004G028082E0AtanH5 q11EdgeS004G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a260380072a17d89 : q11EdgeS004G028082E0AtanH4 = N3.frac (811087751610433860383) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanH4_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 4 2 = q11EdgeS004G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH4 = N3.frac (811087751610433860383) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a260380072a17d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63220848087378969 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-63220848087378969 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH5) = N3.frac (-63220848087378969) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-63220848087378969 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811087751610433860383 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH5)) = N3.frac (811087751610433860383) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811087751610433860383 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811087751610433860383 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH5)) = q11EdgeS004G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 4 1 q11EdgeS004G028082E0AtanH5 q11EdgeS004G028082E0AtanH4 q11EdgeS004G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a0cf848bbed5042 : q11EdgeS004G028082E0AtanH3 = N3.frac (59849813957117316342816261723988016838935) (((77 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanH3_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 3 3 = q11EdgeS004G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH3 = N3.frac (59849813957117316342816261723988016838935) (((77 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9a0cf848bbed5042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH4 = N3.frac (811087751610433860383) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_a260380072a17d89
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63220848087378969 : Int) * (811087751610433860383 : Int) * (((11 * 2 ^ 132 : Nat) : Int) : Int) = (-5697517281121889533952740571884053903 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH4) = N3.frac (-5697517281121889533952740571884053903) (((11 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 132 : Nat) : Int) + (-5697517281121889533952740571884053903 : Int) * 7) * (((77 * 2 ^ 132 : Nat) : Int) : Int) = (59849813957117316342816261723988016838935 : Int) * 7 * ((11 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH4)) = N3.frac (59849813957117316342816261723988016838935) (((77 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (59849813957117316342816261723988016838935 : Int) * ((77 * 2 ^ 132 : Nat) : Int) = (59849813957117316342816261723988016838935 : Int) * ((77 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH4)) = q11EdgeS004G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 3 2 q11EdgeS004G028082E0AtanH4 q11EdgeS004G028082E0AtanH3 q11EdgeS004G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10f07afe4b4c6a46 : q11EdgeS004G028082E0AtanH2 = N3.frac (30914638572004358767117311157125067099191047702335658182761413) (((385 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanH2_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 2 4 = q11EdgeS004G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH2 = N3.frac (30914638572004358767117311157125067099191047702335658182761413) (((385 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_10f07afe4b4c6a46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH3 = N3.frac (59849813957117316342816261723988016838935) (((77 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_9a0cf848bbed5042
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-63220848087378969 : Int) * (59849813957117316342816261723988016838935 : Int) * (((77 * 2 ^ 198 : Nat) : Int) : Int) = (-3783755996240807413091824088462599872271985596620779358015 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((77 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH3) = N3.frac (-3783755996240807413091824088462599872271985596620779358015) (((77 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 198 : Nat) : Int) + (-3783755996240807413091824088462599872271985596620779358015 : Int) * 5) * (((385 * 2 ^ 198 : Nat) : Int) : Int) = (30914638572004358767117311157125067099191047702335658182761413 : Int) * 5 * ((77 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH3)) = N3.frac (30914638572004358767117311157125067099191047702335658182761413) (((385 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (30914638572004358767117311157125067099191047702335658182761413 : Int) * ((385 * 2 ^ 198 : Nat) : Int) = (30914638572004358767117311157125067099191047702335658182761413 : Int) * ((385 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH3)) = q11EdgeS004G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 2 3 q11EdgeS004G028082E0AtanH3 q11EdgeS004G028082E0AtanH2 q11EdgeS004G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09a05a1020c151d8 : q11EdgeS004G028082E0AtanH1 = N3.frac (11406604966223373479348007990278049808813201058094734252609302807173465067789322569) (((1155 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanH1_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 1 5 = q11EdgeS004G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH1 = N3.frac (11406604966223373479348007990278049808813201058094734252609302807173465067789322569) (((1155 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_09a05a1020c151d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH2 = N3.frac (30914638572004358767117311157125067099191047702335658182761413) (((385 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_10f07afe4b4c6a46
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63220848087378969 : Int) * (30914638572004358767117311157125067099191047702335658182761413 : Int) * (((385 * 2 ^ 264 : Nat) : Int) : Int) = (-1954449668836913866382764059410129735029543516933246373212224215484329840923197 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((385 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH2) = N3.frac (-1954449668836913866382764059410129735029543516933246373212224215484329840923197) (((385 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 264 : Nat) : Int) + (-1954449668836913866382764059410129735029543516933246373212224215484329840923197 : Int) * 3) * (((1155 * 2 ^ 264 : Nat) : Int) : Int) = (11406604966223373479348007990278049808813201058094734252609302807173465067789322569 : Int) * 3 * ((385 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH2)) = N3.frac (11406604966223373479348007990278049808813201058094734252609302807173465067789322569) (((1155 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (11406604966223373479348007990278049808813201058094734252609302807173465067789322569 : Int) * ((1155 * 2 ^ 264 : Nat) : Int) = (11406604966223373479348007990278049808813201058094734252609302807173465067789322569 : Int) * ((1155 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH2)) = q11EdgeS004G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 1 4 q11EdgeS004G028082E0AtanH2 q11EdgeS004G028082E0AtanH1 q11EdgeS004G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_251fef20f4c93275 : q11EdgeS004G028082E0AtanH0 = N3.frac (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453) (((385 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanH0_exact : hsum (-q11EdgeS004G028082E0AtanDown ^ 2) 0 6 = q11EdgeS004G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge8 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (-63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082E0AtanH0 = N3.frac (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453) (((385 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_251fef20f4c93275
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082E0AtanH1 = N3.frac (11406604966223373479348007990278049808813201058094734252609302807173465067789322569) (((1155 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_09a05a1020c151d8
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63220848087378969 : Int) * (11406604966223373479348007990278049808813201058094734252609302807173465067789322569 : Int) * (((385 * 2 ^ 330 : Nat) : Int) : Int) = (-240378413254116803507989916861175265031222153370663661943544439826757794594547213312888209095883787 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1155 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH1) = N3.frac (-240378413254116803507989916861175265031222153370663661943544439826757794594547213312888209095883787) (((385 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 330 : Nat) : Int) + (-240378413254116803507989916861175265031222153370663661943544439826757794594547213312888209095883787 : Int) * 1) * (((385 * 2 ^ 330 : Nat) : Int) : Int) = (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453 : Int) * 1 * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH1)) = N3.frac (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453) (((385 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453 : Int) * ((385 * 2 ^ 330 : Nat) : Int) = (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453 : Int) * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082E0AtanDown ^ 2)) * q11EdgeS004G028082E0AtanH1)) = q11EdgeS004G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082E0AtanDown ^ 2) 0 5 q11EdgeS004G028082E0AtanH1 q11EdgeS004G028082E0AtanH0 q11EdgeS004G028082E0AtanH1_exact hBridge33
theorem q11EdgeS004G028082E0AtanP0_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3cda20e27e0c0d2a : q11EdgeS004G028082E0AtanP1 = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP1_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP1 = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_3cda20e27e0c0d2a
  have hBridge2 : q11EdgeS004G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP0 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63220848087378969 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (63220848087378969 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP0 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 0 q11EdgeS004G028082E0AtanP0 q11EdgeS004G028082E0AtanP1 q11EdgeS004G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6dc59cecdc319dd0 : q11EdgeS004G028082E0AtanP2 = N3.frac (3996875632887449042726508223502961) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP2_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP2 = N3.frac (3996875632887449042726508223502961) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_6dc59cecdc319dd0
  have hBridge2 : q11EdgeS004G028082E0AtanP1 = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_3cda20e27e0c0d2a
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63220848087378969 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (3996875632887449042726508223502961 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP1 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (3996875632887449042726508223502961) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3996875632887449042726508223502961 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (3996875632887449042726508223502961 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP1 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 1 q11EdgeS004G028082E0AtanP1 q11EdgeS004G028082E0AtanP2 q11EdgeS004G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_08873585de628916 : q11EdgeS004G028082E0AtanP3 = N3.frac (252685867210924089060885872362309962470638300627209) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP3_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP3 = N3.frac (252685867210924089060885872362309962470638300627209) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_08873585de628916
  have hBridge2 : q11EdgeS004G028082E0AtanP2 = N3.frac (3996875632887449042726508223502961) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_6dc59cecdc319dd0
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3996875632887449042726508223502961 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (252685867210924089060885872362309962470638300627209 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP2 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (252685867210924089060885872362309962470638300627209) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252685867210924089060885872362309962470638300627209 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (252685867210924089060885872362309962470638300627209 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP2 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 2 q11EdgeS004G028082E0AtanP2 q11EdgeS004G028082E0AtanP3 q11EdgeS004G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0eabeb657184bf58 : q11EdgeS004G028082E0AtanP4 = N3.frac (15975014824769446331818180921369384819926167446044152333949575767521) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP4_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP4 = N3.frac (15975014824769446331818180921369384819926167446044152333949575767521) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_0eabeb657184bf58
  have hBridge2 : q11EdgeS004G028082E0AtanP3 = N3.frac (252685867210924089060885872362309962470638300627209) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_08873585de628916
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252685867210924089060885872362309962470638300627209 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (15975014824769446331818180921369384819926167446044152333949575767521 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP3 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (15975014824769446331818180921369384819926167446044152333949575767521) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15975014824769446331818180921369384819926167446044152333949575767521 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (15975014824769446331818180921369384819926167446044152333949575767521 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP3 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 3 q11EdgeS004G028082E0AtanP3 q11EdgeS004G028082E0AtanP4 q11EdgeS004G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5936b04748ac9dc2 : q11EdgeS004G028082E0AtanP5 = N3.frac (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP5_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP5 = N3.frac (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_5936b04748ac9dc2
  have hBridge2 : q11EdgeS004G028082E0AtanP4 = N3.frac (15975014824769446331818180921369384819926167446044152333949575767521) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_0eabeb657184bf58
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15975014824769446331818180921369384819926167446044152333949575767521 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP4 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP4 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 4 q11EdgeS004G028082E0AtanP4 q11EdgeS004G028082E0AtanP5 q11EdgeS004G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4bd069c06af1a54c : q11EdgeS004G028082E0AtanP6 = N3.frac (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanP6_exact : (q11EdgeS004G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G028082E0AtanP6 = N3.frac (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_4bd069c06af1a54c
  have hBridge2 : q11EdgeS004G028082E0AtanP5 = N3.frac (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_5936b04748ac9dc2
  have hBridge3 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-251437563 : Int) * (-251437563 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (63220848087378969 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082E0AtanDown ^ 2) = (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanDown) := pow_two q11EdgeS004G028082E0AtanDown
  have hBridge10 : (q11EdgeS004G028082E0AtanDown ^ 2) = N3.frac (63220848087378969) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1009953985430376126736104662841498373918786517058304723550172528682386106361368665849 : Int) * (63220848087378969 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082E0AtanP5 * (q11EdgeS004G028082E0AtanDown ^ 2)) = N3.frac (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082E0AtanP5 * (q11EdgeS004G028082E0AtanDown ^ 2)) = q11EdgeS004G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082E0AtanDown ^ 2) 5 q11EdgeS004G028082E0AtanP5 q11EdgeS004G028082E0AtanP6 q11EdgeS004G028082E0AtanP5_exact hBridge19
def q11EdgeS004G028082E0AtanSeries : QI := ⟨((-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031 : Rat) / (385 * 2 ^ 429)), ((-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041 : Rat) / (385 * 2 ^ 429))⟩
def q11EdgeS004G028082E0AtanShifted : QI := ⟨((22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993 : Rat) / (36716461181640625 * 2 ^ 429)), ((4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891 : Rat) / (7343292236328125 * 2 ^ 429))⟩
def q11EdgeS004G028082E0AtanPositive : QI := ⟨((11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Rat) / (7343292236328125 * 2 ^ 429)), ((57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Rat) / (36716461181640625 * 2 ^ 429))⟩
def q11EdgeS004G028082E0AtanValue : QI := ⟨((312374427475 : Rat) / 274877906944), ((624748854951 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f66ababe87c5dcd7 : q11EdgeS004G028082E0AtanSeries.lo = N3.frac (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf38c82f346cd13 : q11EdgeS004G028082E0AtanSeries.hi = N3.frac (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanSeries_exact : atser q11EdgeS004G028082E0AtanRatio = q11EdgeS004G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082E0AtanRatio q11EdgeS004G028082E0AtanDown q11EdgeS004G028082E0AtanUp q11EdgeS004G028082E0AtanH0 q11EdgeS004G028082E0AtanP6 q11EdgeS004G028082E0AtanSeries
    q11EdgeS004G028082E0AtanDown_exact q11EdgeS004G028082E0AtanUp_exact q11EdgeS004G028082E0AtanH0_exact q11EdgeS004G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0AtanDown = N3.frac (-251437563) (8589934592) := rfl
  have hBridge5 : q11EdgeS004G028082E0AtanUp = N3.frac (-32184008063) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082E0AtanH0 = N3.frac (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453) (((385 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_251fef20f4c93275
  have hBridge7 : q11EdgeS004G028082E0AtanP6 = N3.frac (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_4bd069c06af1a54c
  have hInt8 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-251437563 : Int) * 1 < (0 : Int) * 8589934592 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251437562 rfl
  have hBridge11 : q11EdgeS004G028082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-251437563 : Int) * (841851150628205474079905367523423050395939008740516124361978139028005146897165183227739684944779838453 : Int) * (((385 * 2 ^ 363 : Nat) : Int) : Int) = (-211673001722701903465911072880708837209581089454351073671780713136476802887280225279231340380903232152156010039 : Int) * 8589934592 * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) = N3.frac (-211673001722701903465911072880708837209581089454351073671780713136476802887280225279231340380903232152156010039) (((385 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082E0AtanDown) = N3.frac (251437563) (8589934592) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-251437563) (8589934592))
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (251437563 : Int) * (63850147488136761675559296238007777304949505067592545656903057441248867635973747929383155402791129681 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (16054325481607678766414426108079743500603211392251619956937938890276630954898810311340396687728085045007607403 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) = N3.frac (16054325481607678766414426108079743500603211392251619956937938890276630954898810311340396687728085045007607403) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16054325481607678766414426108079743500603211392251619956937938890276630954898810311340396687728085045007607403 : Int) * 1 * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (1234948113969821443570340469852287961584862414788586150533687606944356227299908485487722822132929618846739031 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat)) = N3.frac (1234948113969821443570340469852287961584862414788586150533687606944356227299908485487722822132929618846739031) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-211673001722701903465911072880708837209581089454351073671780713136476802887280225279231340380903232152156010039 : Int) * ((1 * 2 ^ 429 : Nat) : Int) - (1234948113969821443570340469852287961584862414788586150533687606944356227299908485487722822132929618846739031 : Int) * ((385 * 2 ^ 363 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031 : Int) * ((385 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) - (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat))) = N3.frac (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-211673001722701903465911072880708837209581089454351073671780713136476802887280225279231340380903232152156010039 : Int) * ((1 * 2 ^ 429 : Nat) : Int) + (1234948113969821443570340469852287961584862414788586150533687606944356227299908485487722822132929618846739031 : Int) * ((385 * 2 ^ 363 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-15618710760370252190490653618912818670262869124596759794875758290151049381510711578506217443925514868664998138564570911361144165161 : Int) * ((385 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) + (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat))) = N3.frac (-15618710760370252190490653618912818670262869124596759794875758290151049381510711578506217443925514868664998138564570911361144165161) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32184008063 : Int) * 8589934592 - (-251437563 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge44 : (q11EdgeS004G028082E0AtanUp - q11EdgeS004G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-15618710760370252190490653618912818670262869124596759794875758290151049381510711578506217443925514868664998138564570911361144165161 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) + (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G028082E0AtanUp - q11EdgeS004G028082E0AtanDown)) = N3.frac (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082E0AtanSeries.lo = N3.frac (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f66ababe87c5dcd7
  have hBridge53 : q11EdgeS004G028082E0AtanSeries.hi = N3.frac (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_eaf38c82f346cd13
  have hInt54 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) - (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat))) = q11EdgeS004G028082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082E0AtanDown * q11EdgeS004G028082E0AtanH0) + (((-q11EdgeS004G028082E0AtanDown) * q11EdgeS004G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G028082E0AtanUp - q11EdgeS004G028082E0AtanDown)) = q11EdgeS004G028082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_358a8e2c86207de6 : q11EdgeS004G028082E0AtanShifted.lo = N3.frac (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9eda42d917ee9d82 : q11EdgeS004G028082E0AtanShifted.hi = N3.frac (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanShifted_exact : atanS q11EdgeS004G028082E0AtanReduced = q11EdgeS004G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082E0AtanReduced q11EdgeS004G028082E0AtanRatio q11EdgeS004G028082E0AtanIndex q11EdgeS004G028082E0AtanSeries q11EdgeS004G028082E0AtanShifted
    q11EdgeS004G028082E0AtanIndex_exact q11EdgeS004G028082E0AtanRatio_exact q11EdgeS004G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082E0AtanSeries.lo = N3.frac (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f66ababe87c5dcd7
  have hBridge9 : q11EdgeS004G028082E0AtanSeries.hi = N3.frac (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_eaf38c82f346cd13
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 429 : Nat) : Int) + (-15618710760370252191441563666669581181812031286383021525296102349538260717421651035853371738946444402490544711606926717873133219031 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) = (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993 : Int) * 1000000000000000000000 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G028082E0AtanSeries.lo) = N3.frac (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 429 : Nat) : Int) + (-15618710759884819474151073635017540896229099802518177407063623987201926406770404286281371809192891108404815977869833254520564192041 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) = (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891 : Int) * 1000000000000000000000 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G028082E0AtanSeries.hi) = N3.frac (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082E0AtanShifted.lo = N3.frac (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_358a8e2c86207de6
  have hBridge21 : q11EdgeS004G028082E0AtanShifted.hi = N3.frac (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_9eda42d917ee9d82
  have hInt22 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) = (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G028082E0AtanSeries.lo) = q11EdgeS004G028082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) = (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G028082E0AtanSeries.hi) = q11EdgeS004G028082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bbf65d83f22c955b : q11EdgeS004G028082E0AtanPositive.lo = N3.frac (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7bdd4f43f4597b : q11EdgeS004G028082E0AtanPositive.hi = N3.frac (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082E0AtanPositive_exact : atanP q11EdgeS004G028082E0AtanMagnitude = q11EdgeS004G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082E0AtanMagnitude q11EdgeS004G028082E0AtanReduced q11EdgeS004G028082E0AtanShifted q11EdgeS004G028082E0AtanPositive
    q11EdgeS004G028082E0AtanReduced_exact q11EdgeS004G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0AtanMagnitude = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (11858612376959494071721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6356942027809494071720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082E0AtanShifted.lo = N3.frac (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_358a8e2c86207de6
  have hBridge24 : q11EdgeS004G028082E0AtanShifted.hi = N3.frac (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_9eda42d917ee9d82
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) - (4422150831776176275728890539970292728289547491170547062164332508710156936199367566064823071231191411042997553361255158889029879408761510803256891 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) = (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082E0AtanShifted.hi) = N3.frac (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) - (22110754158834586907111227740690630554856801156117438324132667897540750215076240365873249178453421785809534675479358114454732218403435259821387993 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) = (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082E0AtanShifted.lo) = N3.frac (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082E0AtanPositive.lo = N3.frac (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_bbf65d83f22c955b
  have hBridge46 : q11EdgeS004G028082E0AtanPositive.hi = N3.frac (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_7c7bdd4f43f4597b
  have hInt47 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) = (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082E0AtanShifted.hi) = q11EdgeS004G028082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) = (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082E0AtanShifted.lo) = q11EdgeS004G028082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082E0AtanValue_exact : atanI q11EdgeS004G028082E0AtanArgument = q11EdgeS004G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082E0AtanArgument q11EdgeS004G028082E0AtanMagnitude q11EdgeS004G028082E0AtanPositive q11EdgeS004G028082E0AtanValue
    q11EdgeS004G028082E0AtanMagnitude_exact q11EdgeS004G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0AtanArgument = N3.frac (11858612376959494071721) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (11858612376959494071721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11858612376959494071721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082E0AtanPositive.lo = N3.frac (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_bbf65d83f22c955b
  have hBridge10 : q11EdgeS004G028082E0AtanPositive.hi = N3.frac (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327) (((36716461181640625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_7c7bdd4f43f4597b
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1249497709900 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) ≤ (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3754459768911181063733437115177964323978239218160241897744689958457636197404022652759701444629797873102117576996214628833615918347276969874292736 rfl
  have hInt13 : (11568967196979914230302963580644719476123401732795422608389967886145013794473664154529252321484278923881936137336411178769314132067105107051563461 : Int) * 1099511627776 < ((1249497709900 : Int)+1) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6425802150458647360126058628526709689379192899489688879238901488768212987635172072948212396141817513550787088189145089051926481652723030125707263 rfl
  have hBridge14 : (rdn q11EdgeS004G028082E0AtanPositive.lo) = N3.frac (1249497709900) 1099511627776 := root129_rdn_cert (1249497709900 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1249497709902 : Int)-1) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) < (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18772299280065541366897069740694847159868408985907787367864845018751578251200430577774968485914887132715483390964901541341965797029370801791434751 rfl
  have hInt17 : (57844835984945865623302549410368676177804432357305026878972769879676351707713508023277774014749909756957831624028263958503310455605531822399852327 : Int) * 1099511627776 ≤ (1249497709902 : Int) * ((36716461181640625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32129010316783600752400408977828522906918751602341866517053112217377667673995543050764600717943189800549039934961897048085746202970629198208565248 rfl
  have hBridge18 : (rup q11EdgeS004G028082E0AtanPositive.hi) = N3.frac (1249497709902) 1099511627776 := root129_rup_cert (1249497709902 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082E0AtanValue.lo = N3.frac (312374427475) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G028082E0AtanValue.hi = N3.frac (624748854951) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249497709900 : Int) * 274877906944 = (312374427475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082E0AtanPositive.lo) = q11EdgeS004G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1249497709902 : Int) * 549755813888 = (624748854951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082E0AtanPositive.hi) = q11EdgeS004G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082E0 : EV := ⟨⟨((297225660741 : Rat) / 549755813888), ((297225660743 : Rat) / 549755813888)⟩, ⟨((1656658588101 : Rat) / 2199023255552), ((1656658588103 : Rat) / 2199023255552)⟩, ⟨((312374427475 : Rat) / 274877906944), ((624748854951 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G028082E0AtU_exact : edge q11EdgeS004G028082E0U q11EdgeS004G028082Y = q11EdgeS004G028082E0 := by
  refine q11Edge082_exact q11EdgeS004G028082E0U q11EdgeS004G028082Y q11EdgeS004G028082E0LogArgument q11EdgeS004G028082E0AtanArgument q11EdgeS004G028082E0LogValue q11EdgeS004G028082E0AtanValue q11EdgeS004G028082E0
    q11EdgeS004G028082E0LogArgument_exact q11EdgeS004G028082E0AtanArgument_exact q11EdgeS004G028082E0LogValue_exact q11EdgeS004G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082E0U = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (11858612376959494071721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11858612376959494071721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082E0LogValue.lo = N3.frac (1656658588101) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082E0LogValue.hi = N3.frac (1656658588103) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1656658588101 : Int) * (2199023255552 : Int) = (1656658588101 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) = N3.frac (1656658588101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1656658588103 : Int) * (2199023255552 : Int) = (1656658588103 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) = N3.frac (1656658588103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082E0AtanValue.lo = N3.frac (312374427475) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G028082E0AtanValue.hi = N3.frac (624748854951) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1656658588101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-542364667451 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-542364667451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11858612376959494071721 : Int) * (-542364667451 : Int) * (13533621040016699808050881495040000 : Int) = (-6431692358259948656706166108253171 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-6431692358259948656706166108253171) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (312374427475 : Int) * (2643285359378261681259937792 : Int) = (2685283008549866567025390625 : Int) * 1230875663169781529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.lo) = N3.frac (2685283008549866567025390625) (2643285359378261681259937792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6431692358259948656706166108253171 : Int) * 2643285359378261681259937792 + (2685283008549866567025390625 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (7316956645515368166463833891746829 : Int) * 13533621040016699808050881495040000 * 2643285359378261681259937792 := rfl
  have hBridge57 : ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.lo)) = N3.frac (7316956645515368166463833891746829) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1656658588103 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-542364667449 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-542364667449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11858612376959494071721 : Int) * (-542364667449 : Int) * (13533621040016699808050881495040000 : Int) = (-6431692358236231431952247120109729 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6431692358236231431952247120109729) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (624748854951 : Int) * (5286570718756523362519875584 : Int) = (5370566017108329493971328125 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.hi) = N3.frac (5370566017108329493971328125) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6431692358236231431952247120109729 : Int) * 5286570718756523362519875584 + (5370566017108329493971328125 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (7316956645561092072614352879890271 : Int) * 13533621040016699808050881495040000 * 5286570718756523362519875584 := rfl
  have hBridge77 : ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.hi)) = N3.frac (7316956645561092072614352879890271) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (594451321482 : Int) * 13533621040016699808050881495040000 ≤ (7316956645515368166463833891746829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2496658888240288726725097427042304 rfl
  have hInt80 : (7316956645515368166463833891746829 : Int) * 1099511627776 < ((594451321482 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11036962151776411081325784067997695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.lo))) = N3.frac (594451321482) 1099511627776 := root129_rdn_cert (594451321482 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((594451321486 : Int)-1) * 13533621040016699808050881495040000 < (7316956645561092072614352879890271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12169762248024380023364810541367295 rfl
  have hInt84 : (7316956645561092072614352879890271 : Int) * 1099511627776 ≤ (594451321486 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1363858791992319784686070953672704 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.hi))) = N3.frac (594451321486) 1099511627776 := root129_rup_cert (594451321486 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082E0.g.lo = N3.frac (297225660741) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (594451321482 : Int) * 549755813888 = (297225660741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.lo))) = q11EdgeS004G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082E0.g.hi = N3.frac (297225660743) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (594451321486 : Int) * 549755813888 = (297225660743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082E0AtanValue.hi))) = q11EdgeS004G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082E0.l.lo = N3.frac (1656658588101) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1656658588101 : Int) * 2199023255552 = (1656658588101 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.lo) = q11EdgeS004G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082E0.l.hi = N3.frac (1656658588103) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1656658588103 : Int) * 2199023255552 = (1656658588103 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082E0LogValue.hi) = q11EdgeS004G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082E0.a.lo = N3.frac (312374427475) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (312374427475 : Int) * 274877906944 = (312374427475 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G028082E0AtanValue.lo = q11EdgeS004G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082E0.a.hi = N3.frac (624748854951) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (624748854951 : Int) * 549755813888 = (624748854951 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G028082E0AtanValue.hi = q11EdgeS004G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082E0_exact : edge (q11EdgeS004G028082X) q11EdgeS004G028082Y = q11EdgeS004G028082E0 := by
  rw [q11EdgeS004G028082E0U_exact]
  exact q11EdgeS004G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
