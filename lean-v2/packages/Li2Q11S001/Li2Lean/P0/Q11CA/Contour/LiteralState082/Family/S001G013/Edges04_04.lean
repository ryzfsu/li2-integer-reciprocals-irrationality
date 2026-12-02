/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P04U : Rat := ((129287699294925042859 : Rat) / 78256693740363205000)
def q11EdgeS001G013082P04LogArgument : Rat := ((16769263497087358560390326287382986893881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082P04AtanArgument : Rat := ((129287699294925042859 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082P04U_exact : q11EdgeS001G013082X - pinnedEdge 4 = q11EdgeS001G013082P04U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (24 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (129287699294925042859 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 4) = N3.frac (129287699294925042859) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P04U = N3.frac (129287699294925042859) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129287699294925042859 : Int) * 78256693740363205000 = (129287699294925042859 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 4) = q11EdgeS001G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P04LogArgument_exact : q11EdgeS001G013082P04U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P04LogArgument := by
  have hBridge1 : q11EdgeS001G013082P04U = N3.frac (129287699294925042859) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129287699294925042859 : Int) * (129287699294925042859 : Int) * (6124110115173001632499805317872025000000 : Int) = (16715309188974961424413763787382986893881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082P04U * q11EdgeS001G013082P04U) = N3.frac (16715309188974961424413763787382986893881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04U ^ 2) = (q11EdgeS001G013082P04U * q11EdgeS001G013082P04U) := pow_two q11EdgeS001G013082P04U
  have hBridge8 : (q11EdgeS001G013082P04U ^ 2) = N3.frac (16715309188974961424413763787382986893881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16715309188974961424413763787382986893881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P04U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P04LogArgument = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 = (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P04U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P04AtanArgument_exact : q11EdgeS001G013082P04U / q11EdgeS001G013082Y = q11EdgeS001G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P04U = N3.frac (129287699294925042859) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129287699294925042859 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (129287699294925042859 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P04U / q11EdgeS001G013082Y) = N3.frac (129287699294925042859) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P04AtanArgument = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129287699294925042859 : Int) * 7345359631250000000 = (129287699294925042859 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P04U / q11EdgeS001G013082Y) = q11EdgeS001G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P04LogK : Int := 2
def q11EdgeS001G013082P04LogDown : Rat := ((752680791883 : Rat) / 1099511627776)
def q11EdgeS001G013082P04LogUp : Rat := ((188170197971 : Rat) / 274877906944)
def q11EdgeS001G013082P04LogY : Rat := ((-346830835893 : Rat) / 1852192419659)
theorem q11EdgeS001G013082P04LogK_exact : logRed q11EdgeS001G013082P04LogArgument = q11EdgeS001G013082P04LogK := by
  have hBridge1 : q11EdgeS001G013082P04LogArgument = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2396365667729098453521191179570612048521 : Int) * 16769263497087358560390326287382986893881 + (-6561816584251235276002857986552115986090 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P04LogArgument.num = (16769263497087358560390326287382986893881 : Int) ∧ q11EdgeS001G013082P04LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (2396365667729098453521191179570612048521) (-6561816584251235276002857986552115986090) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16769263497087358560390326287382986893881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16769263497087358560390326287382986893881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16769263497087358560390326287382986893881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16769263497087358560390326287382986893881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P04LogArgument / pow2z (1 : Int)) = N3.frac (16769263497087358560390326287382986893881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12248220230346003264999610635744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12248220230346003264999610635744049999999 rfl
  have hInt41 : (4 : Int) * 12248220230346003264999610635744050000000 < (16769263497087358560390326287382986893881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314909569878062621172536319172760681642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16769263497087358560390326287382986893881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G013082P04LogDown_exact : rdn (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK) = q11EdgeS001G013082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogArgument = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16769263497087358560390326287382986893881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK) = N3.frac (16769263497087358560390326287382986893881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752680791883 : Int) * 24496440460692006529999221271488100000000 ≤ (16769263497087358560390326287382986893881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18759036438914792167229453008880184038656 rfl
  have hInt18 : (16769263497087358560390326287382986893881 : Int) * 1099511627776 < ((752680791883 : Int)+1) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737404021777214362769768262607915961343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK)) = N3.frac (752680791883) 1099511627776 := root129_rdn_cert (752680791883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P04LogDown = N3.frac (752680791883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752680791883 : Int) * 1099511627776 = (752680791883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK)) = q11EdgeS001G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P04LogUp_exact : rup (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK) = q11EdgeS001G013082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogArgument = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16769263497087358560390326287382986893881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (16769263497087358560390326287382986893881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK) = N3.frac (16769263497087358560390326287382986893881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752680791884 : Int)-1) * 24496440460692006529999221271488100000000 < (16769263497087358560390326287382986893881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18759036438914792167229453008880184038655 rfl
  have hInt18 : (16769263497087358560390326287382986893881 : Int) * 1099511627776 ≤ (752680791884 : Int) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737404021777214362769768262607915961344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK)) = N3.frac (752680791884) 1099511627776 := root129_rup_cert (752680791884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P04LogUp = N3.frac (188170197971) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752680791884 : Int) * 274877906944 = (188170197971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P04LogArgument / pow2z q11EdgeS001G013082P04LogK)) = q11EdgeS001G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P04LogY_exact : logCoordinate q11EdgeS001G013082P04LogDown = q11EdgeS001G013082P04LogY := by
  have hBridge1 : q11EdgeS001G013082P04LogDown = N3.frac (752680791883) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752680791883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346830835893 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P04LogDown - (1 : Rat)) = N3.frac (-346830835893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752680791883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852192419659 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P04LogDown + (1 : Rat)) = N3.frac (1852192419659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346830835893 : Int) * 1099511627776 * (1852192419659 : Int) = (-346830835893 : Int) * 1099511627776 * (1852192419659 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P04LogDown - (1 : Rat)) / (q11EdgeS001G013082P04LogDown + (1 : Rat))) = N3.frac (-346830835893) (1852192419659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P04LogDown = ((q11EdgeS001G013082P04LogDown - (1 : Rat)) / (q11EdgeS001G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P04LogDown = N3.frac (-346830835893) (1852192419659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt23 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346830835893 : Int) * 1852192419659 = (-346830835893 : Int) * 1852192419659 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P04LogDown = q11EdgeS001G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P04LogH0 : Rat := ((185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372 : Rat) / 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385)
def q11EdgeS001G013082P04LogH1 : Rat := ((54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089 : Rat) / 159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755)
def q11EdgeS001G013082P04LogH2 : Rat := ((3188953707263912169300337706358583805353887020984467972182960857697388987232 : Rat) / 15544521012773530764455188238375185434053800204536875534034469218152786975785)
def q11EdgeS001G013082P04LogH3 : Rat := ((133092394802276421378021833360474834089445775827335 : Rat) / 906223113962791335656205209872229246379619717303997)
def q11EdgeS001G013082P04LogH4 : Rat := ((38819409012401006740406132 : Rat) / 339631059184783855797951819)
def q11EdgeS001G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P04LogP1 : Rat := ((120291628726237097107449 : Rat) / 3430616759442261169676281)
def q11EdgeS001G013082P04LogP2 : Rat := ((14470075941610869977518583488998308682651287601 : Rat) / 11769131350166121242288379348989990212722333990961)
def q11EdgeS001G013082P04LogP3 : Rat := ((1740629002808710438851848714113224345499316154728449068304532498439849 : Rat) / 40375379253957222764818670749026455672867013518277598789699920047150096041)
def q11EdgeS001G013082P04LogP4 : Rat := ((209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201 : Rat) / 138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521)
def q11EdgeS001G013082P04LogP5 : Rat := ((25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249 : Rat) / 475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401)
def q11EdgeS001G013082P04LogP6 : Rat := ((3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801 : Rat) / 1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681)
theorem q11EdgeS001G013082P04LogH6_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 6 0 = q11EdgeS001G013082P04LogH6 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P04LogH5_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 5 1 = q11EdgeS001G013082P04LogH5 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3430616759442261169676281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH6)) = q11EdgeS001G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 5 0 q11EdgeS001G013082P04LogH6 q11EdgeS001G013082P04LogH5 q11EdgeS001G013082P04LogH6_exact hBridge32
theorem q11EdgeS001G013082P04LogH4_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 4 2 = q11EdgeS001G013082P04LogH4 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH4 = N3.frac (38819409012401006740406132) (339631059184783855797951819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37736784353864872866439091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (1 : Int) * (37736784353864872866439091 : Int) = (120291628726237097107449 : Int) * 3430616759442261169676281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH5) = N3.frac (120291628726237097107449) (37736784353864872866439091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37736784353864872866439091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339631059184783855797951819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37736784353864872866439091 + (120291628726237097107449 : Int) * 9) * (339631059184783855797951819 : Int) = (38819409012401006740406132 : Int) * 9 * 37736784353864872866439091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH5)) = N3.frac (38819409012401006740406132) (339631059184783855797951819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339631059184783855797951819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339631059184783855797951819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38819409012401006740406132 : Int) * 339631059184783855797951819 = (38819409012401006740406132 : Int) * 339631059184783855797951819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH5)) = q11EdgeS001G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 4 1 q11EdgeS001G013082P04LogH5 q11EdgeS001G013082P04LogH4 q11EdgeS001G013082P04LogH5_exact hBridge32
theorem q11EdgeS001G013082P04LogH3_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 3 3 = q11EdgeS001G013082P04LogH3 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH3 = N3.frac (133092394802276421378021833360474834089445775827335) (906223113962791335656205209872229246379619717303997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH4 = N3.frac (38819409012401006740406132) (339631059184783855797951819) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339631059184783855797951819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129460444851827333665172172838889892339945673900571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (38819409012401006740406132 : Int) * (129460444851827333665172172838889892339945673900571 : Int) = (518849992921298244692808645940705964214300275252 : Int) * 3430616759442261169676281 * 339631059184783855797951819 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH4) = N3.frac (518849992921298244692808645940705964214300275252) (129460444851827333665172172838889892339945673900571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129460444851827333665172172838889892339945673900571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (906223113962791335656205209872229246379619717303997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129460444851827333665172172838889892339945673900571 + (518849992921298244692808645940705964214300275252 : Int) * 7) * (906223113962791335656205209872229246379619717303997 : Int) = (133092394802276421378021833360474834089445775827335 : Int) * 7 * 129460444851827333665172172838889892339945673900571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH4)) = N3.frac (133092394802276421378021833360474834089445775827335) (906223113962791335656205209872229246379619717303997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (906223113962791335656205209872229246379619717303997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (906223113962791335656205209872229246379619717303997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133092394802276421378021833360474834089445775827335 : Int) * 906223113962791335656205209872229246379619717303997 = (133092394802276421378021833360474834089445775827335 : Int) * 906223113962791335656205209872229246379619717303997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH4)) = q11EdgeS001G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 3 2 q11EdgeS001G013082P04LogH4 q11EdgeS001G013082P04LogH3 q11EdgeS001G013082P04LogH4_exact hBridge32
theorem q11EdgeS001G013082P04LogH2_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 2 4 = q11EdgeS001G013082P04LogH2 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH2 = N3.frac (3188953707263912169300337706358583805353887020984467972182960857697388987232) (15544521012773530764455188238375185434053800204536875534034469218152786975785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH3 = N3.frac (133092394802276421378021833360474834089445775827335) (906223113962791335656205209872229246379619717303997) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (906223113962791335656205209872229246379619717303997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3108904202554706152891037647675037086810760040907375106806893843630557395157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (133092394802276421378021833360474834089445775827335 : Int) * (3108904202554706152891037647675037086810760040907375106806893843630557395157 : Int) = (16009900941841203281860011736709343708625396015418573075213402813366318415 : Int) * 3430616759442261169676281 * 906223113962791335656205209872229246379619717303997 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH3) = N3.frac (16009900941841203281860011736709343708625396015418573075213402813366318415) (3108904202554706152891037647675037086810760040907375106806893843630557395157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3108904202554706152891037647675037086810760040907375106806893843630557395157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15544521012773530764455188238375185434053800204536875534034469218152786975785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3108904202554706152891037647675037086810760040907375106806893843630557395157 + (16009900941841203281860011736709343708625396015418573075213402813366318415 : Int) * 5) * (15544521012773530764455188238375185434053800204536875534034469218152786975785 : Int) = (3188953707263912169300337706358583805353887020984467972182960857697388987232 : Int) * 5 * 3108904202554706152891037647675037086810760040907375106806893843630557395157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH3)) = N3.frac (3188953707263912169300337706358583805353887020984467972182960857697388987232) (15544521012773530764455188238375185434053800204536875534034469218152786975785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15544521012773530764455188238375185434053800204536875534034469218152786975785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15544521012773530764455188238375185434053800204536875534034469218152786975785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3188953707263912169300337706358583805353887020984467972182960857697388987232 : Int) * 15544521012773530764455188238375185434053800204536875534034469218152786975785 = (3188953707263912169300337706358583805353887020984467972182960857697388987232 : Int) * 15544521012773530764455188238375185434053800204536875534034469218152786975785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH3)) = q11EdgeS001G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 2 3 q11EdgeS001G013082P04LogH3 q11EdgeS001G013082P04LogH2 q11EdgeS001G013082P04LogH3_exact hBridge32
theorem q11EdgeS001G013082P04LogH1_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 1 5 = q11EdgeS001G013082P04LogH1 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH1 = N3.frac (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089) (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH2 = N3.frac (3188953707263912169300337706358583805353887020984467972182960857697388987232) (15544521012773530764455188238375185434053800204536875534034469218152786975785) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15544521012773530764455188238375185434053800204536875534034469218152786975785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (3188953707263912169300337706358583805353887020984467972182960857697388987232 : Int) * (53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585 : Int) = (383604435379347903667530517235109873385102515924235254174954984158085597925277337461864494793091168 : Int) * 3430616759442261169676281 * 15544521012773530764455188238375185434053800204536875534034469218152786975785 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH2) = N3.frac (383604435379347903667530517235109873385102515924235254174954984158085597925277337461864494793091168) (53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585 + (383604435379347903667530517235109873385102515924235254174954984158085597925277337461864494793091168 : Int) * 3) * (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 : Int) = (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089 : Int) * 3 * 53327294303923265757308800138254509437133035617014847908433980716878564387432080646655233721435855585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH2)) = N3.frac (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089) (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089 : Int) * 159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 = (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089 : Int) * 159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH2)) = q11EdgeS001G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 1 4 q11EdgeS001G013082P04LogH2 q11EdgeS001G013082P04LogH1 q11EdgeS001G013082P04LogH2_exact hBridge32
theorem q11EdgeS001G013082P04LogH0_exact : hsum (q11EdgeS001G013082P04LogY ^ 2) 0 6 = q11EdgeS001G013082P04LogH0 := by
  have hBridge1 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt2 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge6 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge8 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P04LogH0 = N3.frac (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372) (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P04LogH1 = N3.frac (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089) (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755) := rfl
  have hInt19 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120291628726237097107449 : Int) * (54478107610061309468311391689959839057288343164787553670958845669352821181207912659040827205815129089 : Int) * (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) = (2184420098112495607464381094069832176275382784653921628006232217003101235351018183988222249695054368959015200904414812827987 : Int) * 3430616759442261169676281 * 159981882911769797271926400414763528311399106851044543725301942150635693162296241939965701164307566755 := rfl
  have hBridge23 : ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH1) = N3.frac (2184420098112495607464381094069832176275382784653921628006232217003101235351018183988222249695054368959015200904414812827987) (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 + (2184420098112495607464381094069832176275382784653921628006232217003101235351018183988222249695054368959015200904414812827987 : Int) * 1) * (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) = (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372 : Int) * 1 * 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH1)) = N3.frac (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372) (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372 : Int) * 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 = (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372 : Int) * 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P04LogY ^ 2) * q11EdgeS001G013082P04LogH1)) = q11EdgeS001G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 0 5 q11EdgeS001G013082P04LogH1 q11EdgeS001G013082P04LogH0 q11EdgeS001G013082P04LogH1_exact hBridge32
theorem q11EdgeS001G013082P04LogP0_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P04LogP0 := by
  have hBridge1 : q11EdgeS001G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P04LogP1_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P04LogP1 := by
  have hBridge1 : q11EdgeS001G013082P04LogP1 = N3.frac (120291628726237097107449) (3430616759442261169676281) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120291628726237097107449 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP0 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120291628726237097107449 : Int) * 3430616759442261169676281 = (120291628726237097107449 : Int) * 3430616759442261169676281 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP0 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 0 q11EdgeS001G013082P04LogP0 q11EdgeS001G013082P04LogP1 q11EdgeS001G013082P04LogP0_exact hBridge19
theorem q11EdgeS001G013082P04LogP2_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P04LogP2 := by
  have hBridge1 : q11EdgeS001G013082P04LogP2 = N3.frac (14470075941610869977518583488998308682651287601) (11769131350166121242288379348989990212722333990961) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP1 = N3.frac (120291628726237097107449) (3430616759442261169676281) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11769131350166121242288379348989990212722333990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120291628726237097107449 : Int) * (120291628726237097107449 : Int) * (11769131350166121242288379348989990212722333990961 : Int) = (14470075941610869977518583488998308682651287601 : Int) * 3430616759442261169676281 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP1 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (14470075941610869977518583488998308682651287601) (11769131350166121242288379348989990212722333990961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11769131350166121242288379348989990212722333990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11769131350166121242288379348989990212722333990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14470075941610869977518583488998308682651287601 : Int) * 11769131350166121242288379348989990212722333990961 = (14470075941610869977518583488998308682651287601 : Int) * 11769131350166121242288379348989990212722333990961 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP1 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 1 q11EdgeS001G013082P04LogP1 q11EdgeS001G013082P04LogP2 q11EdgeS001G013082P04LogP1_exact hBridge19
theorem q11EdgeS001G013082P04LogP3_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P04LogP3 := by
  have hBridge1 : q11EdgeS001G013082P04LogP3 = N3.frac (1740629002808710438851848714113224345499316154728449068304532498439849) (40375379253957222764818670749026455672867013518277598789699920047150096041) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP2 = N3.frac (14470075941610869977518583488998308682651287601) (11769131350166121242288379348989990212722333990961) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (11769131350166121242288379348989990212722333990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40375379253957222764818670749026455672867013518277598789699920047150096041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14470075941610869977518583488998308682651287601 : Int) * (120291628726237097107449 : Int) * (40375379253957222764818670749026455672867013518277598789699920047150096041 : Int) = (1740629002808710438851848714113224345499316154728449068304532498439849 : Int) * 11769131350166121242288379348989990212722333990961 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP2 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (1740629002808710438851848714113224345499316154728449068304532498439849) (40375379253957222764818670749026455672867013518277598789699920047150096041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40375379253957222764818670749026455672867013518277598789699920047150096041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40375379253957222764818670749026455672867013518277598789699920047150096041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1740629002808710438851848714113224345499316154728449068304532498439849 : Int) * 40375379253957222764818670749026455672867013518277598789699920047150096041 = (1740629002808710438851848714113224345499316154728449068304532498439849 : Int) * 40375379253957222764818670749026455672867013518277598789699920047150096041 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP2 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 2 q11EdgeS001G013082P04LogP2 q11EdgeS001G013082P04LogP3 q11EdgeS001G013082P04LogP2_exact hBridge19
theorem q11EdgeS001G013082P04LogP4_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P04LogP4 := by
  have hBridge1 : q11EdgeS001G013082P04LogP4 = N3.frac (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201) (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP3 = N3.frac (1740629002808710438851848714113224345499316154728449068304532498439849) (40375379253957222764818670749026455672867013518277598789699920047150096041) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (40375379253957222764818670749026455672867013518277598789699920047150096041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1740629002808710438851848714113224345499316154728449068304532498439849 : Int) * (120291628726237097107449 : Int) * (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 : Int) = (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201 : Int) * 40375379253957222764818670749026455672867013518277598789699920047150096041 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP3 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201) (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201 : Int) * 138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 = (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201 : Int) * 138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP3 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 3 q11EdgeS001G013082P04LogP3 q11EdgeS001G013082P04LogP4 q11EdgeS001G013082P04LogP3_exact hBridge19
theorem q11EdgeS001G013082P04LogP5_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P04LogP5 := by
  have hBridge1 : q11EdgeS001G013082P04LogP5 = N3.frac (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249) (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP4 = N3.frac (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201) (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209383097755985705410914893778542084014310483606885258736183110203492413833538679303216335201 : Int) * (120291628726237097107449 : Int) * (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 : Int) = (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249 : Int) * 138512452737463027941061818540920803732813079524713890671257092771113154253070339341961646029703521 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP4 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249) (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249 : Int) * 475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 = (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249 : Int) * 475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP4 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 4 q11EdgeS001G013082P04LogP4 q11EdgeS001G013082P04LogP5 q11EdgeS001G013082P04LogP4_exact hBridge19
theorem q11EdgeS001G013082P04LogP6_exact : (q11EdgeS001G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P04LogP6 := by
  have hBridge1 : q11EdgeS001G013082P04LogP6 = N3.frac (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801) (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681) := rfl
  have hBridge2 : q11EdgeS001G013082P04LogP5 = N3.frac (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249) (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401) := rfl
  have hBridge3 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hInt4 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge8 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge10 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge9.trans hBridge8
  have hInt11 : (475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25187033856812440346279639083970831385083341779033060239160775502217238726245637626600626665903708819804443498012249 : Int) * (120291628726237097107449 : Int) * (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 : Int) = (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801 : Int) * 475183141752594770159892927822737733545721045531849166295228833971059929311477604339932039992750021430690490859489975885401 * 3430616759442261169676281 := rfl
  have hBridge15 : (q11EdgeS001G013082P04LogP5 * (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801) (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801 : Int) * 1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 = (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801 : Int) * 1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 := rfl
  have hBridge19 : (q11EdgeS001G013082P04LogP5 * (q11EdgeS001G013082P04LogY ^ 2)) = q11EdgeS001G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04LogY ^ 2) 5 q11EdgeS001G013082P04LogP5 q11EdgeS001G013082P04LogP6 q11EdgeS001G013082P04LogP5_exact hBridge19
def q11EdgeS001G013082P04LogPositive : QI := ⟨((69222104579 : Rat) / 68719476736), ((276888418713 : Rat) / 274877906944)⟩
theorem q11EdgeS001G013082P04LogPositive_exact : logPos q11EdgeS001G013082P04LogArgument q11EdgeS001G013082P04LogK = q11EdgeS001G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P04LogArgument q11EdgeS001G013082P04LogK q11EdgeS001G013082P04LogDown q11EdgeS001G013082P04LogUp q11EdgeS001G013082P04LogY q11EdgeS001G013082P04LogH0 q11EdgeS001G013082P04LogP6 q11EdgeS001G013082P04LogPositive
    q11EdgeS001G013082P04LogDown_exact q11EdgeS001G013082P04LogUp_exact q11EdgeS001G013082P04LogY_exact q11EdgeS001G013082P04LogH0_exact q11EdgeS001G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04LogDown = N3.frac (752680791883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P04LogUp = N3.frac (188170197971) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082P04LogY = N3.frac (-346830835893) (1852192419659) := rfl
  have hBridge7 : q11EdgeS001G013082P04LogH0 = N3.frac (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372) (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385) := rfl
  have hBridge8 : q11EdgeS001G013082P04LogP6 = N3.frac (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801) (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752680791883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752680791882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852192419659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852192419658 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346830835893 : Int) * 1 < (0 : Int) * 1852192419659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346830835892 rfl
  have hBridge16 : q11EdgeS001G013082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P04LogY) = N3.frac (346830835893) (1852192419659) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346830835893) (1852192419659))
  have hInt18 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346830835893 : Int) * (185129929672861482119023158305823859591377985314415850651669333295861174020269895854862057646903812619774854181808055528707372 : Int) * (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) = (-64208768257250851880543674911833754952101092062317127904527123642837547662734543304805863261885601974285154857338674493102537888551303196 : Int) * 1852192419659 * 182945509574748986511558777211754027415102602529761929023663101078858072784918877670873835397208758250815838980903640715879385 := rfl
  have hBridge22 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0) = N3.frac (-64208768257250851880543674911833754952101092062317127904527123642837547662734543304805863261885601974285154857338674493102537888551303196) (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64208768257250851880543674911833754952101092062317127904527123642837547662734543304805863261885601974285154857338674493102537888551303196 : Int) * (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) = (-128417536514501703761087349823667509904202184124634255809054247285675095325469086609611726523771203948570309714677348986205075777102606392 : Int) * 1 * 338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) = N3.frac (-128417536514501703761087349823667509904202184124634255809054247285675095325469086609611726523771203948570309714677348986205075777102606392) (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3019390831812445998891044246965989343259412643027422396401232954917023645843163253272359968378308411382176077194103657350024363844903359206891254494632057094779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346830835893 : Int) * (3029789325418845692825363480111719753143286855993300180150324164833799862681284760844195150214545830739544259462670958827480633619071142801 : Int) * (3019390831812445998891044246965989343259412643027422396401232954917023645843163253272359968378308411382176077194103657350024363844903359206891254494632057094779 : Int) = (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 1852192419659 * 1630171249900879302328234389956048556895846275479793819877441592971874503755161928074875819787579665146097910825551831672833181363164996675523873681 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) = N3.frac (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293) (3019390831812445998891044246965989343259412643027422396401232954917023645843163253272359968378308411382176077194103657350024363844903359206891254494632057094779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852192419659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346830835893 : Int) * (-346830835893 : Int) * (3430616759442261169676281 : Int) = (120291628726237097107449 : Int) * 1852192419659 * 1852192419659 := rfl
  have hBridge37 : (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) = N3.frac (120291628726237097107449) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P04LogY ^ 2) = (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogY) := pow_two q11EdgeS001G013082P04LogY
  have hBridge39 : (q11EdgeS001G013082P04LogY ^ 2) = N3.frac (120291628726237097107449) (3430616759442261169676281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3430616759442261169676281 - (120291628726237097107449 : Int) * 1) * (3430616759442261169676281 : Int) = (3310325130716024072568832 : Int) * 1 * 3430616759442261169676281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2)) = N3.frac (3310325130716024072568832) (3430616759442261169676281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3019390831812445998891044246965989343259412643027422396401232954917023645843163253272359968378308411382176077194103657350024363844903359206891254494632057094779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3430616759442261169676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2913518486870355740336883510145129982834496242960541891635528323548881092930708230778750896220237343521005608569923962938388097333042736365592978730835129663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3310325130716024072568832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 3430616759442261169676281 * (2913518486870355740336883510145129982834496242960541891635528323548881092930708230778750896220237343521005608569923962938388097333042736365592978730835129663488 : Int) = (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 3019390831812445998891044246965989343259412643027422396401232954917023645843163253272359968378308411382176077194103657350024363844903359206891254494632057094779 * (3310325130716024072568832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))) = N3.frac (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293) (2913518486870355740336883510145129982834496242960541891635528323548881092930708230778750896220237343521005608569923962938388097333042736365592978730835129663488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2913518486870355740336883510145129982834496242960541891635528323548881092930708230778750896220237343521005608569923962938388097333042736365592978730835129663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * (1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 : Int) = (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 1 * 2913518486870355740336883510145129982834496242960541891635528323548881092930708230778750896220237343521005608569923962938388097333042736365592978730835129663488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2)))) = N3.frac (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293) (1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G013082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G013082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188170197971 : Int) * 1099511627776 - (752680791883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752680791883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752680791883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752680791883 : Int) = (1 : Int) * 1099511627776 * (752680791883 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) / q11EdgeS001G013082P04LogDown) = N3.frac (1) (752680791883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128417536514501703761087349823667509904202184124634255809054247285675095325469086609611726523771203948570309714677348986205075777102606392 : Int) * 1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 - (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715) * (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) = (-212551899578866203697418720608932428202631805807885352792071078280382293687329120419329101983960324630068758918633964211279652657704100950611517656030604763759877 : Int) * 338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 * 1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) = N3.frac (-212551899578866203697418720608932428202631805807885352792071078280382293687329120419329101983960324630068758918633964211279652657704100950611517656030604763759877) (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-212551899578866203697418720608932428202631805807885352792071078280382293687329120419329101983960324630068758918633964211279652657704100950611517656030604763759877 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) * (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Int) = (53878259031702791842623471205132032045851396728900068870927252258366761954603496971083552325426671303013635540539132658847457940517999846578909015342363576199636233215228533771 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogK : Rat) * L2.lo)) = N3.frac (53878259031702791842623471205132032045851396728900068870927252258366761954603496971083552325426671303013635540539132658847457940517999846578909015342363576199636233215228533771) (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128417536514501703761087349823667509904202184124634255809054247285675095325469086609611726523771203948570309714677348986205075777102606392 : Int) * 1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 + (1050824364314706843977803528678703243008445794465636218289204416484223921793218609850754800285727628762754229879307843680550895337371722203905599356293 : Int) * 338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715) * (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) = (-212551898769731443175094450746023711120030308691382091053531190197694892994476700638550772398879128410058484771313207204212613023679911540835291559023293259414267 : Int) * 338850286045003077454402005135638001453517110579347881879557978654885627200144432717242435413269773319325369212842046991867029047146829715 * 1456759243435177870168441755072564991417248121480270945817764161774440546465354115389375448110118671760502804284961981469194048666521368182796489365417564831744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) = N3.frac (-212551898769731443175094450746023711120030308691382091053531190197694892994476700638550772398879128410058484771313207204212613023679911540835291559023293259414267) (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752680791883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-212551898769731443175094450746023711120030308691382091053531190197694892994476700638550772398879128410058484771313207204212613023679911540835291559023293259414267 : Int) * 752680791883 + (1 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) * (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) = (-212551898768986303515931041644258073209863581390089210949024456237666951859496297520754897385760649728251951179847307261529844713897504338153344589046458187086587 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 * 752680791883 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) / q11EdgeS001G013082P04LogDown)) = N3.frac (-212551898768986303515931041644258073209863581390089210949024456237666951859496297520754897385760649728251951179847307261529844713897504338153344589046458187086587) (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-212551898768986303515931041644258073209863581390089210949024456237666951859496297520754897385760649728251951179847307261529844713897504338153344589046458187086587 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440) * (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Int) = (53878259108938957860404670048336477117338625558207817368550495885557843045159880228295287461361310048385132392825609588226481979129032078690787647359248192114366619645146014709 : Int) * 560852308722543480014850075702937521695640526769904314139839202283159610389161334424909547522395688627793579649710362865639708736610726750376648405685762460221440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) / q11EdgeS001G013082P04LogDown)) + ((q11EdgeS001G013082P04LogK : Rat) * L2.hi)) = N3.frac (53878259108938957860404670048336477117338625558207817368550495885557843045159880228295287461361310048385132392825609588226481979129032078690787647359248192114366619645146014709) (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107553673264 : Int) * 53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 ≤ (53878259031702791842623471205132032045851396728900068870927252258366761954603496971083552325426671303013635540539132658847457940517999846578909015342363576199636233215228533771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3268383207162501021712693621351891530052484077815860476918155516252894555306090053059547336680152346427087672870739747949704814564536464616988138268275905545083318393997623296 rfl
  have hInt115 : (53878259031702791842623471205132032045851396728900068870927252258366761954603496971083552325426671303013635540539132658847457940517999846578909015342363576199636233215228533771 : Int) * 1099511627776 < ((1107553673264 : Int)+1) * 53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50218661005421372728482816833106108814761866695986354540385235204415861013118262061132418483860818325016239243796279415719853590034722602000657927032261438454916681606002376703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogK : Rat) * L2.lo))) = N3.frac (1107553673264) 1099511627776 := root129_rdn_cert (1107553673264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107553674852 : Int)-1) * 53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 < (53878259108938957860404670048336477117338625558207817368550495885557843045159880228295287461361310048385132392825609588226481979129032078690787647359248192114366619645146014709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41391839224536559361885198906208999617235211925051695722321146281800024110047075231277068204092586657031747016112244567810040356474730576649596467093273377273154129891828957183 rfl
  have hInt119 : (53878259108938957860404670048336477117338625558207817368550495885557843045159880228295287461361310048385132392825609588226481979129032078690787647359248192114366619645146014709 : Int) * 1099511627776 ≤ (1107553674852 : Int) * 53487044212583873750195510454458000344814350773802215017303390720668755568424352114191965820540970671443326916667019163669558404599259066617646065300537344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12095204988047314388310311548249000727579138848750519294982244438868731458377276882914897616448384014411579900554774595859518048124528489968049598207263966726845870108171042816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) / q11EdgeS001G013082P04LogDown)) + ((q11EdgeS001G013082P04LogK : Rat) * L2.hi))) = N3.frac (1107553674852) 1099511627776 := root129_rup_cert (1107553674852 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P04LogPositive.lo = N3.frac (69222104579) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G013082P04LogPositive.hi = N3.frac (276888418713) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107553673264 : Int) * 68719476736 = (69222104579 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogK : Rat) * L2.lo))) = q11EdgeS001G013082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107553674852 : Int) * 274877906944 = (276888418713 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P04LogY * q11EdgeS001G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P04LogY) * q11EdgeS001G013082P04LogP6) / ((1 : Rat) - (q11EdgeS001G013082P04LogY ^ 2))))) + ((q11EdgeS001G013082P04LogUp - q11EdgeS001G013082P04LogDown) / q11EdgeS001G013082P04LogDown)) + ((q11EdgeS001G013082P04LogK : Rat) * L2.hi))) = q11EdgeS001G013082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P04LogValue : QI := ⟨((69222104579 : Rat) / 68719476736), ((276888418713 : Rat) / 274877906944)⟩
theorem q11EdgeS001G013082P04LogValue_exact : logI q11EdgeS001G013082P04LogArgument = q11EdgeS001G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P04LogArgument q11EdgeS001G013082P04LogK q11EdgeS001G013082P04LogPositive q11EdgeS001G013082P04LogValue q11EdgeS001G013082P04LogK_exact q11EdgeS001G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04LogArgument = N3.frac (16769263497087358560390326287382986893881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (16769263497087358560390326287382986893881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16769263497087358560390326287382986893880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P04LogPositive.lo = N3.frac (69222104579) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G013082P04LogPositive.hi = N3.frac (276888418713) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G013082P04LogValue.lo = N3.frac (69222104579) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G013082P04LogValue.hi = N3.frac (276888418713) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69222104579 : Int) * 68719476736 = (69222104579 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G013082P04LogPositive.lo = q11EdgeS001G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276888418713 : Int) * 274877906944 = (276888418713 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G013082P04LogPositive.hi = q11EdgeS001G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P04AtanMagnitude : Rat := ((129287699294925042859 : Rat) / 7345359631250000000)
def q11EdgeS001G013082P04AtanReduced : Rat := ((7345359631250000000 : Rat) / 129287699294925042859)
def q11EdgeS001G013082P04AtanRatio : Rat := ((7345359631250000000 : Rat) / 129287699294925042859)
def q11EdgeS001G013082P04AtanDown : Rat := ((31233862033 : Rat) / 549755813888)
def q11EdgeS001G013082P04AtanUp : Rat := ((62467724067 : Rat) / 1099511627776)
def q11EdgeS001G013082P04AtanIndex : Nat := 0
theorem q11EdgeS001G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P04AtanArgument = q11EdgeS001G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P04AtanArgument = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (129287699294925042859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129287699294925042859 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P04AtanMagnitude = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129287699294925042859 : Int) * 7345359631250000000 = (129287699294925042859 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082P04AtanArgument = q11EdgeS001G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P04AtanMagnitude = q11EdgeS001G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P04AtanMagnitude = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (129287699294925042859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121942339663675042858 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (129287699294925042859 : Int) = (7345359631250000000 : Int) * 1 * (129287699294925042859 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P04AtanMagnitude) = N3.frac (7345359631250000000) (129287699294925042859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P04AtanReduced = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hInt14 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 129287699294925042859 = (7345359631250000000 : Int) * 129287699294925042859 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P04AtanMagnitude) = q11EdgeS001G013082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P04AtanIndex_exact : atIdx q11EdgeS001G013082P04AtanReduced = q11EdgeS001G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P04AtanReduced = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129287699294925042859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129287699294925042858 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 129287699294925042859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70524822244925042858 rfl
  have hBridge13 : q11EdgeS001G013082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P04AtanIndex]
theorem q11EdgeS001G013082P04AtanRatio_exact : (q11EdgeS001G013082P04AtanReduced - (q11EdgeS001G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P04AtanReduced * ((q11EdgeS001G013082P04AtanIndex : Rat) / 4)) = q11EdgeS001G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P04AtanReduced = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 129287699294925042859) * (129287699294925042859 : Int) = (7345359631250000000 : Int) * 129287699294925042859 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P04AtanReduced - ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (129287699294925042859) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129287699294925042859 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P04AtanReduced * ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P04AtanReduced * ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (129287699294925042859 : Int) = (7345359631250000000 : Int) * 129287699294925042859 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P04AtanReduced - ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P04AtanReduced * ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (129287699294925042859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P04AtanRatio = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hInt35 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129287699294925042859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 129287699294925042859 = (7345359631250000000 : Int) * 129287699294925042859 := rfl
  have hBridge38 : ((q11EdgeS001G013082P04AtanReduced - ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P04AtanReduced * ((q11EdgeS001G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P04AtanDown_exact : rdn q11EdgeS001G013082P04AtanRatio = q11EdgeS001G013082P04AtanDown := by
  have hBridge1 : q11EdgeS001G013082P04AtanRatio = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hInt2 : 0 < (129287699294925042859 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62467724066 : Int) * 129287699294925042859 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72446286130764255306 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((62467724066 : Int)+1) * 129287699294925042859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56841413164160787552 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P04AtanRatio) = N3.frac (62467724066) 1099511627776 := root129_rdn_cert (62467724066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62467724066 : Int) * 549755813888 = (31233862033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P04AtanRatio) = q11EdgeS001G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P04AtanUp_exact : rup q11EdgeS001G013082P04AtanRatio = q11EdgeS001G013082P04AtanUp := by
  have hBridge1 : q11EdgeS001G013082P04AtanRatio = N3.frac (7345359631250000000) (129287699294925042859) := rfl
  have hInt2 : 0 < (129287699294925042859 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62467724067 : Int)-1) * 129287699294925042859 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72446286130764255305 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (62467724067 : Int) * 129287699294925042859 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56841413164160787553 rfl
  have hBridge5 : (rup q11EdgeS001G013082P04AtanRatio) = N3.frac (62467724067) 1099511627776 := root129_rup_cert (62467724067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P04AtanUp = N3.frac (62467724067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62467724067 : Int) * 1099511627776 = (62467724067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P04AtanRatio) = q11EdgeS001G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P04AtanH0 : Rat := ((793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G013082P04AtanH1 : Rat := ((874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G013082P04AtanH2 : Rat := ((1735240130756322131920958283758268520348580451189778089040317059298148367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G013082P04AtanH3 : Rat := ((820036219653546328914351124991028736929618624605 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G013082P04AtanH4 : Rat := ((301433274245705629127653 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P04AtanP1 : Rat := ((975554137496478893089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082P04AtanP2 : Rat := ((951705875186498845418800609668878691961921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082P04AtanP3 : Rat := ((928440604217896474652925370551499453413003921814249739818063969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082P04AtanP4 : Rat := ((905744072864499718766360570693452996757428351622792589491440543780468400576114010241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082P04AtanP5 : Rat := ((883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082P04AtanP6 : Rat := ((862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082P04AtanH6_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 6 0 = q11EdgeS001G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P04AtanH5_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 5 1 = q11EdgeS001G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-975554137496478893089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH6)) = q11EdgeS001G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 5 0 q11EdgeS001G013082P04AtanH6 q11EdgeS001G013082P04AtanH5 q11EdgeS001G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bcb2319ae42a5034 : q11EdgeS001G013082P04AtanH4 = N3.frac (301433274245705629127653) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanH4_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 4 2 = q11EdgeS001G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH4 = N3.frac (301433274245705629127653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bcb2319ae42a5034
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-975554137496478893089 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-88686739772407172099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH5) = N3.frac (-88686739772407172099) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-88686739772407172099 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301433274245705629127653 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH5)) = N3.frac (301433274245705629127653) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301433274245705629127653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301433274245705629127653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH5)) = q11EdgeS001G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 4 1 q11EdgeS001G013082P04AtanH5 q11EdgeS001G013082P04AtanH4 q11EdgeS001G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0af839271540c2c9 : q11EdgeS001G013082P04AtanH3 = N3.frac (820036219653546328914351124991028736929618624605) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanH3_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 3 3 = q11EdgeS001G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH3 = N3.frac (820036219653546328914351124991028736929618624605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0af839271540c2c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH4 = N3.frac (301433274245705629127653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bcb2319ae42a5034
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-975554137496478893089 : Int) * (301433274245705629127653 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-294064477869508939317370487411494518120490117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH4) = N3.frac (-294064477869508939317370487411494518120490117) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-294064477869508939317370487411494518120490117 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820036219653546328914351124991028736929618624605 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH4)) = N3.frac (820036219653546328914351124991028736929618624605) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820036219653546328914351124991028736929618624605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820036219653546328914351124991028736929618624605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH4)) = q11EdgeS001G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 3 2 q11EdgeS001G013082P04AtanH4 q11EdgeS001G013082P04AtanH3 q11EdgeS001G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_17f34ece49c09b9d : q11EdgeS001G013082P04AtanH2 = N3.frac (1735240130756322131920958283758268520348580451189778089040317059298148367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanH2_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 2 4 = q11EdgeS001G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH2 = N3.frac (1735240130756322131920958283758268520348580451189778089040317059298148367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17f34ece49c09b9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH3 = N3.frac (820036219653546328914351124991028736929618624605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0af839271540c2c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-975554137496478893089 : Int) * (820036219653546328914351124991028736929618624605 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-799989726979988502520038707108378733819801959431864572127809019854845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH3) = N3.frac (-799989726979988502520038707108378733819801959431864572127809019854845) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-799989726979988502520038707108378733819801959431864572127809019854845 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735240130756322131920958283758268520348580451189778089040317059298148367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH3)) = N3.frac (1735240130756322131920958283758268520348580451189778089040317059298148367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735240130756322131920958283758268520348580451189778089040317059298148367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735240130756322131920958283758268520348580451189778089040317059298148367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH3)) = q11EdgeS001G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 2 3 q11EdgeS001G013082P04AtanH3 q11EdgeS001G013082P04AtanH2 q11EdgeS001G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ebfd23f5ede07004 : q11EdgeS001G013082P04AtanH1 = N3.frac (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanH1_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 1 5 = q11EdgeS001G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH1 = N3.frac (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ebfd23f5ede07004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH2 = N3.frac (1735240130756322131920958283758268520348580451189778089040317059298148367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17f34ece49c09b9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-975554137496478893089 : Int) * (1735240130756322131920958283758268520348580451189778089040317059298148367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1692820689109261094061661047169628764943376663069411681714400885708265251760592555475452935663 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH2) = N3.frac (-1692820689109261094061661047169628764943376663069411681714400885708265251760592555475452935663) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1692820689109261094061661047169628764943376663069411681714400885708265251760592555475452935663 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH2)) = N3.frac (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH2)) = q11EdgeS001G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 1 4 q11EdgeS001G013082P04AtanH2 q11EdgeS001G013082P04AtanH1 q11EdgeS001G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_90139f334f485dc4 : q11EdgeS001G013082P04AtanH0 = N3.frac (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanH0_exact : hsum (-q11EdgeS001G013082P04AtanDown ^ 2) 0 6 = q11EdgeS001G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge8 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (-975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P04AtanH0 = N3.frac (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90139f334f485dc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P04AtanH1 = N3.frac (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ebfd23f5ede07004
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-975554137496478893089 : Int) * (874395612012826514888271460623935730740072150084776450991876883572624044150455258039880090534417 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-853020257107878769236552135572631696624716318590195939335389337062401617503350590597172225191844580399945458617944113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH1) = N3.frac (-853020257107878769236552135572631696624716318590195939335389337062401617503350590597172225191844580399945458617944113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-853020257107878769236552135572631696624716318590195939335389337062401617503350590597172225191844580399945458617944113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH1)) = N3.frac (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P04AtanDown ^ 2)) * q11EdgeS001G013082P04AtanH1)) = q11EdgeS001G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P04AtanDown ^ 2) 0 5 q11EdgeS001G013082P04AtanH1 q11EdgeS001G013082P04AtanH0 q11EdgeS001G013082P04AtanH1_exact hBridge33
theorem q11EdgeS001G013082P04AtanP0_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7f51c568be59150 : q11EdgeS001G013082P04AtanP1 = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP1_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP1 = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7f51c568be59150
  have hBridge2 : q11EdgeS001G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP0 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (975554137496478893089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (975554137496478893089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP0 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 0 q11EdgeS001G013082P04AtanP0 q11EdgeS001G013082P04AtanP1 q11EdgeS001G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3099b97b612f1d5e : q11EdgeS001G013082P04AtanP2 = N3.frac (951705875186498845418800609668878691961921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP2_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP2 = N3.frac (951705875186498845418800609668878691961921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3099b97b612f1d5e
  have hBridge2 : q11EdgeS001G013082P04AtanP1 = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7f51c568be59150
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (975554137496478893089 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (951705875186498845418800609668878691961921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP1 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (951705875186498845418800609668878691961921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (951705875186498845418800609668878691961921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (951705875186498845418800609668878691961921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP1 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 1 q11EdgeS001G013082P04AtanP1 q11EdgeS001G013082P04AtanP2 q11EdgeS001G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d3d73c9b73ed553 : q11EdgeS001G013082P04AtanP3 = N3.frac (928440604217896474652925370551499453413003921814249739818063969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP3_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP3 = N3.frac (928440604217896474652925370551499453413003921814249739818063969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d3d73c9b73ed553
  have hBridge2 : q11EdgeS001G013082P04AtanP2 = N3.frac (951705875186498845418800609668878691961921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3099b97b612f1d5e
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (951705875186498845418800609668878691961921 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (928440604217896474652925370551499453413003921814249739818063969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP2 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (928440604217896474652925370551499453413003921814249739818063969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928440604217896474652925370551499453413003921814249739818063969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (928440604217896474652925370551499453413003921814249739818063969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP2 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 2 q11EdgeS001G013082P04AtanP2 q11EdgeS001G013082P04AtanP3 q11EdgeS001G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0d316a5cce9a4a4 : q11EdgeS001G013082P04AtanP4 = N3.frac (905744072864499718766360570693452996757428351622792589491440543780468400576114010241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP4_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP4 = N3.frac (905744072864499718766360570693452996757428351622792589491440543780468400576114010241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0d316a5cce9a4a4
  have hBridge2 : q11EdgeS001G013082P04AtanP3 = N3.frac (928440604217896474652925370551499453413003921814249739818063969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d3d73c9b73ed553
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928440604217896474652925370551499453413003921814249739818063969 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (905744072864499718766360570693452996757428351622792589491440543780468400576114010241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP3 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (905744072864499718766360570693452996757428351622792589491440543780468400576114010241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905744072864499718766360570693452996757428351622792589491440543780468400576114010241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (905744072864499718766360570693452996757428351622792589491440543780468400576114010241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP3 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 3 q11EdgeS001G013082P04AtanP3 q11EdgeS001G013082P04AtanP4 q11EdgeS001G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4f96c346d6adf017 : q11EdgeS001G013082P04AtanP5 = N3.frac (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP5_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP5 = N3.frac (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4f96c346d6adf017
  have hBridge2 : q11EdgeS001G013082P04AtanP4 = N3.frac (905744072864499718766360570693452996757428351622792589491440543780468400576114010241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0d316a5cce9a4a4
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (905744072864499718766360570693452996757428351622792589491440543780468400576114010241 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP4 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP4 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 4 q11EdgeS001G013082P04AtanP4 q11EdgeS001G013082P04AtanP5 q11EdgeS001G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3f24b42baf8fa37 : q11EdgeS001G013082P04AtanP6 = N3.frac (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanP6_exact : (q11EdgeS001G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P04AtanP6 = N3.frac (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3f24b42baf8fa37
  have hBridge2 : q11EdgeS001G013082P04AtanP5 = N3.frac (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4f96c346d6adf017
  have hBridge3 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31233862033 : Int) * (31233862033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (975554137496478893089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P04AtanDown ^ 2) = (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanDown) := pow_two q11EdgeS001G013082P04AtanDown
  have hBridge10 : (q11EdgeS001G013082P04AtanDown ^ 2) = N3.frac (975554137496478893089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (883602377795874955795548973030553526548696690876083908423227490268307942595984401010239250714516490124449 : Int) * (975554137496478893089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P04AtanP5 * (q11EdgeS001G013082P04AtanDown ^ 2)) = N3.frac (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P04AtanP5 * (q11EdgeS001G013082P04AtanDown ^ 2)) = q11EdgeS001G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P04AtanDown ^ 2) 5 q11EdgeS001G013082P04AtanP5 q11EdgeS001G013082P04AtanP6 q11EdgeS001G013082P04AtanP5_exact hBridge19
def q11EdgeS001G013082P04AtanSeries : QI := ⟨((97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Rat) / (4095 * 2 ^ 507)), ((97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G013082P04AtanShifted : QI := ⟨((97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Rat) / (4095 * 2 ^ 507)), ((97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G013082P04AtanPositive : QI := ⟨((49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Rat) / (78105926513671875 * 2 ^ 507)), ((49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G013082P04AtanValue : QI := ⟨((208088523017 : Rat) / 137438953472), ((832354092069 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7f9028549ac7e9a8 : q11EdgeS001G013082P04AtanSeries.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdadc984d21bb2e1 : q11EdgeS001G013082P04AtanSeries.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanSeries_exact : atser q11EdgeS001G013082P04AtanRatio = q11EdgeS001G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P04AtanRatio q11EdgeS001G013082P04AtanDown q11EdgeS001G013082P04AtanUp q11EdgeS001G013082P04AtanH0 q11EdgeS001G013082P04AtanP6 q11EdgeS001G013082P04AtanSeries
    q11EdgeS001G013082P04AtanDown_exact q11EdgeS001G013082P04AtanUp_exact q11EdgeS001G013082P04AtanH0_exact q11EdgeS001G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04AtanDown = N3.frac (31233862033) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P04AtanUp = N3.frac (62467724067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P04AtanH0 = N3.frac (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90139f334f485dc4
  have hBridge7 : q11EdgeS001G013082P04AtanP6 = N3.frac (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3f24b42baf8fa37
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31233862033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31233862033 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (31233862033 : Int) * (793491424662204822150308896283322622613782827373993208886502205692531349295880415335514435473288054738261674825967466447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (24783801682267919044630050454845805273546618674423959578639959448550711382434860587856195282652560158561817077765777132752154706751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) = N3.frac (24783801682267919044630050454845805273546618674423959578639959448550711382434860587856195282652560158561817077765777132752154706751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31233862033 : Int) * (862001955560492685119944316469688879747820317380236118763164069540423881094716148950047168944201044445429766156336839376032961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) = N3.frac (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat)) = N3.frac (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((24783801682267919044630050454845805273546618674423959578639959448550711382434860587856195282652560158561817077765777132752154706751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) - ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat))) = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((24783801682267919044630050454845805273546618674423959578639959448550711382434860587856195282652560158561817077765777132752154706751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (26923650152152625712542052837256752096477747625528566934412069150568417218450761201602851083645417697623054313518477549746295310734469713 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (97375777726182058974103881411118877241794289370367098804108925779154306278841593614931030712624963052350936162406648073190862484319394594851408987930890667 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) + ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat))) = N3.frac (97375777726182058974103881411118877241794289370367098804108925779154306278841593614931030712624963052350936162406648073190862484319394594851408987930890667) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62467724067 : Int) * 549755813888 - (31233862033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082P04AtanUp - q11EdgeS001G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((97375777726182058974103881411118877241794289370367098804108925779154306278841593614931030712624963052350936162406648073190862484319394594851408987930890667 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) + ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P04AtanUp - q11EdgeS001G013082P04AtanDown)) = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P04AtanSeries.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f9028549ac7e9a8
  have hBridge52 : q11EdgeS001G013082P04AtanSeries.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdadc984d21bb2e1
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) - ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat))) = q11EdgeS001G013082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanH0) + ((q11EdgeS001G013082P04AtanDown * q11EdgeS001G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P04AtanUp - q11EdgeS001G013082P04AtanDown)) = q11EdgeS001G013082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b754fe6472d6402 : q11EdgeS001G013082P04AtanShifted.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6d529974cd7fdd5 : q11EdgeS001G013082P04AtanShifted.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanShifted_exact : atanS q11EdgeS001G013082P04AtanReduced = q11EdgeS001G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P04AtanReduced q11EdgeS001G013082P04AtanRatio q11EdgeS001G013082P04AtanIndex q11EdgeS001G013082P04AtanSeries q11EdgeS001G013082P04AtanShifted
    q11EdgeS001G013082P04AtanIndex_exact q11EdgeS001G013082P04AtanRatio_exact q11EdgeS001G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04AtanSeries.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f9028549ac7e9a8
  have hBridge5 : q11EdgeS001G013082P04AtanSeries.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdadc984d21bb2e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P04AtanSeries.lo) = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P04AtanSeries.hi) = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P04AtanShifted.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b754fe6472d6402
  have hBridge17 : q11EdgeS001G013082P04AtanShifted.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6d529974cd7fdd5
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P04AtanSeries.lo) = q11EdgeS001G013082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P04AtanSeries.hi) = q11EdgeS001G013082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39fa07b4059a94a2 : q11EdgeS001G013082P04AtanPositive.lo = N3.frac (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4fc94a0ff5afe27 : q11EdgeS001G013082P04AtanPositive.hi = N3.frac (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P04AtanPositive_exact : atanP q11EdgeS001G013082P04AtanMagnitude = q11EdgeS001G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P04AtanMagnitude q11EdgeS001G013082P04AtanReduced q11EdgeS001G013082P04AtanShifted q11EdgeS001G013082P04AtanPositive
    q11EdgeS001G013082P04AtanReduced_exact q11EdgeS001G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04AtanMagnitude = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (129287699294925042859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121942339663675042858 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P04AtanShifted.lo = N3.frac (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b754fe6472d6402
  have hBridge24 : q11EdgeS001G013082P04AtanShifted.hi = N3.frac (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6d529974cd7fdd5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (97375777727742552176440794031664243532810282537120090673519699321972695896720731465329827125514691261829085530314300817690637889685222165701834467463270827 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P04AtanShifted.hi) = N3.frac (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (97375777726182042012204285554964678340301001898613278023127921696157137599238028756828183088645406042554753465793498570666644967678538254685363225214971477 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P04AtanShifted.lo) = N3.frac (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P04AtanPositive.lo = N3.frac (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39fa07b4059a94a2
  have hBridge46 : q11EdgeS001G013082P04AtanPositive.hi = N3.frac (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fc94a0ff5afe27
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P04AtanShifted.hi) = q11EdgeS001G013082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P04AtanShifted.lo) = q11EdgeS001G013082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P04AtanValue_exact : atanI q11EdgeS001G013082P04AtanArgument = q11EdgeS001G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P04AtanArgument q11EdgeS001G013082P04AtanMagnitude q11EdgeS001G013082P04AtanPositive q11EdgeS001G013082P04AtanValue
    q11EdgeS001G013082P04AtanMagnitude_exact q11EdgeS001G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04AtanArgument = N3.frac (129287699294925042859) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (129287699294925042859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129287699294925042859 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P04AtanPositive.lo = N3.frac (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39fa07b4059a94a2
  have hBridge10 : q11EdgeS001G013082P04AtanPositive.hi = N3.frac (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4fc94a0ff5afe27
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1664708184136 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32182044037087597535482713090255877871321034225597912770404741625704888020959074901968029383400261736894315145704820244083638366716788610297834045031431431109205752283136 rfl
  have hInt13 : (49548450569541702264308151087881267453989134517885632942698469483807737701576389085978399648970160408059599436749188946551403356035266595837632350905212314617262228631361 : Int) * 1099511627776 < ((1664708184136 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 543870365585012224536846989111843145102669823587512798281972613439808991436292046877163556234937295168382538627109665053921851924326342225067128011768568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P04AtanPositive.lo) = N3.frac (1664708184136) 1099511627776 := root129_rdn_cert (1664708184136 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1664708184138 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32182399933816827101440637847146042093280875248554019863217272702794738852294821655693558619509146145026313177726480107615620249072713705506561457540171564562749170122751 rfl
  have hInt17 : (49548450569571466633754245802653945329611690216203210009282506370024573152659772888888403148773448987861395516813743768749985752423667500399961220309123061918634058715327 : Int) * 1099511627776 ≤ (1664708184138 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 543514468855782658578922232221678923142828800631405705469441536349958160100545293151634320126052887036384506605449801521939969568401247016339715503028435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G013082P04AtanPositive.hi) = N3.frac (1664708184138) 1099511627776 := root129_rup_cert (1664708184138 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P04AtanValue.lo = N3.frac (208088523017) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G013082P04AtanValue.hi = N3.frac (832354092069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664708184136 : Int) * 137438953472 = (208088523017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P04AtanPositive.lo) = q11EdgeS001G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664708184138 : Int) * 549755813888 = (832354092069 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P04AtanPositive.hi) = q11EdgeS001G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P04 : EV := ⟨⟨((-372676843927 : Rat) / 549755813888), ((-372676843271 : Rat) / 549755813888)⟩, ⟨((69222104579 : Rat) / 137438953472), ((276888418713 : Rat) / 549755813888)⟩, ⟨((208088523017 : Rat) / 137438953472), ((832354092069 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G013082P04AtU_exact : edge q11EdgeS001G013082P04U q11EdgeS001G013082Y = q11EdgeS001G013082P04 := by
  refine q11Edge082_exact q11EdgeS001G013082P04U q11EdgeS001G013082Y q11EdgeS001G013082P04LogArgument q11EdgeS001G013082P04AtanArgument q11EdgeS001G013082P04LogValue q11EdgeS001G013082P04AtanValue q11EdgeS001G013082P04
    q11EdgeS001G013082P04LogArgument_exact q11EdgeS001G013082P04AtanArgument_exact q11EdgeS001G013082P04LogValue_exact q11EdgeS001G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P04U = N3.frac (129287699294925042859) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (129287699294925042859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129287699294925042859 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P04LogValue.lo = N3.frac (69222104579) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G013082P04LogValue.hi = N3.frac (276888418713) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69222104579 : Int) * (137438953472 : Int) = (69222104579 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) = N3.frac (69222104579) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276888418713 : Int) * (549755813888 : Int) = (276888418713 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) = N3.frac (276888418713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P04AtanValue.lo = N3.frac (208088523017) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G013082P04AtanValue.hi = N3.frac (832354092069) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69222104579 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68216848893 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68216848893) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10755518089854332180375797760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129287699294925042859 : Int) * (-68216848893 : Int) * (10755518089854332180375797760000 : Int) = (-8819599446525524290473951705087 : Int) * 78256693740363205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-8819599446525524290473951705087) (10755518089854332180375797760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134443976123179152254697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (208088523017 : Int) * (134443976123179152254697472 : Int) = (19106062958693853218515625 : Int) * 15651338748072641 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.lo) = N3.frac (19106062958693853218515625) (134443976123179152254697472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10755518089854332180375797760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134443976123179152254697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10755518089854332180375797760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8819599446525524290473951705087 : Int) * 134443976123179152254697472 + (19106062958693853218515625 : Int) * 10755518089854332180375797760000) * (10755518089854332180375797760000 : Int) = (-7291114409830016032992701705087 : Int) * 10755518089854332180375797760000 * 134443976123179152254697472 := rfl
  have hBridge57 : ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.lo)) = N3.frac (-7291114409830016032992701705087) (10755518089854332180375797760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276888418713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272867395175 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272867395175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1720882894376693148860127641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129287699294925042859 : Int) * (-272867395175 : Int) * (1720882894376693148860127641600 : Int) = (-1411135909390995221672422592213 : Int) * 78256693740363205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1411135909390995221672422592213) (1720882894376693148860127641600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (832354092069 : Int) * (537775904492716609018789888 : Int) = (76424251834867229869453125 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.hi) = N3.frac (76424251834867229869453125) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1720882894376693148860127641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1720882894376693148860127641600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1411135909390995221672422592213 : Int) * 537775904492716609018789888 + (76424251834867229869453125 : Int) * 1720882894376693148860127641600) * (1720882894376693148860127641600 : Int) = (-1166578303519420086090172592213 : Int) * 1720882894376693148860127641600 * 537775904492716609018789888 := rfl
  have hBridge77 : ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.hi)) = N3.frac (-1166578303519420086090172592213) (1720882894376693148860127641600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10755518089854332180375797760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-745353687854 : Int) * 10755518089854332180375797760000 ≤ (-7291114409830016032992701705087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728401466015535054337343488 rfl
  have hInt80 : (-7291114409830016032992701705087 : Int) * 1099511627776 < ((-745353687854 : Int)+1) * 10755518089854332180375797760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10669789688388316645321460416511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.lo))) = N3.frac (-745353687854) 1099511627776 := root129_rdn_cert (-745353687854 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1720882894376693148860127641600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-745353686542 : Int)-1) * 1720882894376693148860127641600 < (-1166578303519420086090172592213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1654154155831493547199154880511 rfl
  have hInt84 : (-1166578303519420086090172592213 : Int) * 1099511627776 ≤ (-745353686542 : Int) * 1720882894376693148860127641600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66728738545199601660972761088 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.hi))) = N3.frac (-745353686542) 1099511627776 := root129_rup_cert (-745353686542 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P04.g.lo = N3.frac (-372676843927) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-745353687854 : Int) * 549755813888 = (-372676843927 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.lo))) = q11EdgeS001G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P04.g.hi = N3.frac (-372676843271) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-745353686542 : Int) * 549755813888 = (-372676843271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P04AtanValue.hi))) = q11EdgeS001G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P04.l.lo = N3.frac (69222104579) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69222104579 : Int) * 137438953472 = (69222104579 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.lo) = q11EdgeS001G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P04.l.hi = N3.frac (276888418713) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276888418713 : Int) * 549755813888 = (276888418713 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P04LogValue.hi) = q11EdgeS001G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P04.a.lo = N3.frac (208088523017) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208088523017 : Int) * 137438953472 = (208088523017 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G013082P04AtanValue.lo = q11EdgeS001G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P04.a.hi = N3.frac (832354092069) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832354092069 : Int) * 549755813888 = (832354092069 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G013082P04AtanValue.hi = q11EdgeS001G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P04_exact : edge (q11EdgeS001G013082X - pinnedEdge 4) q11EdgeS001G013082Y = q11EdgeS001G013082P04 := by
  rw [q11EdgeS001G013082P04U_exact]
  exact q11EdgeS001G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
