/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082F01U : Rat := ((4884629103849593088941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082F01LogArgument : Rat := ((23867513009342995606725185516622309936501481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082F01AtanArgument : Rat := ((4884629103849593088941 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082F01U_exact : q11EdgeS001G000082X + frequencyEdge 1 = q11EdgeS001G000082F01U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 2 + (3 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (4884629103849593088941 : Int) * 1251206922395609045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G000082X + frequencyEdge 1) = N3.frac (4884629103849593088941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082F01U = N3.frac (4884629103849593088941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4884629103849593088941 : Int) * 1251206922395609045000 = (4884629103849593088941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X + frequencyEdge 1) = q11EdgeS001G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082F01LogArgument_exact : q11EdgeS001G000082F01U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082F01LogArgument := by
  have hBridge1 : q11EdgeS001G000082F01U = N3.frac (4884629103849593088941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4884629103849593088941 : Int) * (4884629103849593088941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (23859601482174478865619560516622309936501481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082F01U * q11EdgeS001G000082F01U) = N3.frac (23859601482174478865619560516622309936501481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01U ^ 2) = (q11EdgeS001G000082F01U * q11EdgeS001G000082F01U) := pow_two q11EdgeS001G000082F01U
  have hBridge8 : (q11EdgeS001G000082F01U ^ 2) = N3.frac (23859601482174478865619560516622309936501481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23859601482174478865619560516622309936501481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082F01U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082F01LogArgument = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 = (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082F01U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082F01AtanArgument_exact : q11EdgeS001G000082F01U / q11EdgeS001G000082Y = q11EdgeS001G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G000082F01U = N3.frac (4884629103849593088941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4884629103849593088941 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (4884629103849593088941 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082F01U / q11EdgeS001G000082Y) = N3.frac (4884629103849593088941) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082F01AtanArgument = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884629103849593088941 : Int) * 88946765925000000000 = (4884629103849593088941 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082F01U / q11EdgeS001G000082Y) = q11EdgeS001G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082F01LogK : Int := 4
def q11EdgeS001G000082F01LogDown : Rat := ((261920049143 : Rat) / 274877906944)
def q11EdgeS001G000082F01LogUp : Rat := ((1047680196573 : Rat) / 1099511627776)
def q11EdgeS001G000082F01LogY : Rat := ((-12957857801 : Rat) / 536797956087)
theorem q11EdgeS001G000082F01LogK_exact : logRed q11EdgeS001G000082F01LogArgument = q11EdgeS001G000082F01LogK := by
  have hBridge1 : q11EdgeS001G000082F01LogArgument = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38160840308616042214130746663246161743079 : Int) * 23867513009342995606725185516622309936501481 + (581790761147573893595519818472449524276721 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082F01LogArgument.num = (23867513009342995606725185516622309936501481 : Int) ∧ q11EdgeS001G000082F01LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-38160840308616042214130746663246161743079) (581790761147573893595519818472449524276721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23867513009342995606725185516622309936501481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23867513009342995606725185516622309936501481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23867513009342995606725185516622309936501481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25048300202411066162818007943772992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23867513009342995606725185516622309936501481 : Int) * 1 * (25048300202411066162818007943772992400000000 : Int) = (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082F01LogArgument / pow2z (4 : Int)) = N3.frac (23867513009342995606725185516622309936501481) (25048300202411066162818007943772992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25048300202411066162818007943772992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25048300202411066162818007943772992399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23867513009342995606725185516622309936501481 : Int) * 3 ≤ (4 : Int) * 25048300202411066162818007943772992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28590661781615277831096475225225039790495557 rfl
  have hBridge42 : (q11EdgeS001G000082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25048300202411066162818007943772992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25048300202411066162818007943772992399999999 rfl
  have hInt45 : (2 : Int) * 25048300202411066162818007943772992400000000 ≤ (23867513009342995606725185516622309936501481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21505938623206854494539540662320945009504443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23867513009342995606725185516622309936501481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G000082F01LogDown_exact : rdn (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK) = q11EdgeS001G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogArgument = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25048300202411066162818007943772992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23867513009342995606725185516622309936501481 : Int) * 1 * (25048300202411066162818007943772992400000000 : Int) = (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK) = N3.frac (23867513009342995606725185516622309936501481) (25048300202411066162818007943772992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25048300202411066162818007943772992400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047680196572 : Int) * 25048300202411066162818007943772992400000000 ≤ (23867513009342995606725185516622309936501481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11080210045157140083429302703260520144736256 rfl
  have hInt18 : (23867513009342995606725185516622309936501481 : Int) * 1099511627776 < ((1047680196572 : Int)+1) * 25048300202411066162818007943772992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13968090157253926079388705240512472255263743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK)) = N3.frac (1047680196572) 1099511627776 := root129_rdn_cert (1047680196572 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F01LogDown = N3.frac (261920049143) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047680196572 : Int) * 274877906944 = (261920049143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK)) = q11EdgeS001G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F01LogUp_exact : rup (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK) = q11EdgeS001G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogArgument = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25048300202411066162818007943772992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23867513009342995606725185516622309936501481 : Int) * 1 * (25048300202411066162818007943772992400000000 : Int) = (23867513009342995606725185516622309936501481 : Int) * 1565518762650691635176125496485812025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK) = N3.frac (23867513009342995606725185516622309936501481) (25048300202411066162818007943772992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25048300202411066162818007943772992400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047680196573 : Int)-1) * 25048300202411066162818007943772992400000000 < (23867513009342995606725185516622309936501481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080210045157140083429302703260520144736255 rfl
  have hInt18 : (23867513009342995606725185516622309936501481 : Int) * 1099511627776 ≤ (1047680196573 : Int) * 25048300202411066162818007943772992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13968090157253926079388705240512472255263744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK)) = N3.frac (1047680196573) 1099511627776 := root129_rup_cert (1047680196573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F01LogUp = N3.frac (1047680196573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047680196573 : Int) * 1099511627776 = (1047680196573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082F01LogArgument / pow2z q11EdgeS001G000082F01LogK)) = q11EdgeS001G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F01LogY_exact : logCoordinate q11EdgeS001G000082F01LogDown = q11EdgeS001G000082F01LogY := by
  have hBridge1 : q11EdgeS001G000082F01LogDown = N3.frac (261920049143) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((261920049143 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-12957857801 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082F01LogDown - (1 : Rat)) = N3.frac (-12957857801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((261920049143 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (536797956087 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082F01LogDown + (1 : Rat)) = N3.frac (536797956087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12957857801 : Int) * 274877906944 * (536797956087 : Int) = (-12957857801 : Int) * 274877906944 * (536797956087 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082F01LogDown - (1 : Rat)) / (q11EdgeS001G000082F01LogDown + (1 : Rat))) = N3.frac (-12957857801) (536797956087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082F01LogDown = ((q11EdgeS001G000082F01LogDown - (1 : Rat)) / (q11EdgeS001G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082F01LogDown = N3.frac (-12957857801) (536797956087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt23 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12957857801 : Int) * 536797956087 = (-12957857801 : Int) * 536797956087 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082F01LogDown = q11EdgeS001G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082F01LogH0 : Rat := ((109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004 : Rat) / 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695)
def q11EdgeS001G000082F01LogH1 : Rat := ((126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909 : Rat) / 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655)
def q11EdgeS001G000082F01LogH2 : Rat := ((263292573940221198779729485653036509001618241451799398122188823976318624 : Rat) / 1315914919155688755018068343594508094312726854502714551573656132335415495)
def q11EdgeS001G000082F01LogH3 : Rat := ((913761751936694714800014559712732026878621763735 : Rat) / 6393433309152936600440051842762736066665538655597)
def q11EdgeS001G000082F01LogH4 : Rat := ((352353739662234112540852 : Rat) / 3169672502250988583867259)
def q11EdgeS001G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F01LogP1 : Rat := ((167906078790936555601 : Rat) / 288152045659180780351569)
def q11EdgeS001G000082F01LogP2 : Rat := ((28192451294948194621166320741973764471201 : Rat) / 83031601417570605200520153802113455411240761761)
def q11EdgeS001G000082F01LogP3 : Rat := ((4733683948439212893196009886873549548257835796837348099746801 : Rat) / 23925725802830704636692151701718328987504124627322082755884656951553009)
def q11EdgeS001G000082F01LogP4 : Rat := ((794814310018026135785827631022163335067151883746826098758409464205255363158382401 : Rat) / 6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121)
def q11EdgeS001G000082F01LogP5 : Rat := ((133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001 : Rat) / 1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849)
def q11EdgeS001G000082F01LogP6 : Rat := ((22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601 : Rat) / 572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081)
theorem q11EdgeS001G000082F01LogH6_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 6 0 = q11EdgeS001G000082F01LogH6 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082F01LogH5_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 5 1 = q11EdgeS001G000082F01LogH5 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288152045659180780351569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH6)) = q11EdgeS001G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 5 0 q11EdgeS001G000082F01LogH6 q11EdgeS001G000082F01LogH5 q11EdgeS001G000082F01LogH6_exact hBridge32
theorem q11EdgeS001G000082F01LogH4_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 4 2 = q11EdgeS001G000082F01LogH4 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH4 = N3.frac (352353739662234112540852) (3169672502250988583867259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (1 : Int) * (3169672502250988583867259 : Int) = (167906078790936555601 : Int) * 288152045659180780351569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH5) = N3.frac (167906078790936555601) (3169672502250988583867259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3169672502250988583867259 + (167906078790936555601 : Int) * 9) * (3169672502250988583867259 : Int) = (352353739662234112540852 : Int) * 9 * 3169672502250988583867259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH5)) = N3.frac (352353739662234112540852) (3169672502250988583867259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352353739662234112540852 : Int) * 3169672502250988583867259 = (352353739662234112540852 : Int) * 3169672502250988583867259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH5)) = q11EdgeS001G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 4 1 q11EdgeS001G000082F01LogH5 q11EdgeS001G000082F01LogH4 q11EdgeS001G000082F01LogH5_exact hBridge32
theorem q11EdgeS001G000082F01LogH3_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 3 3 = q11EdgeS001G000082F01LogH3 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH3 = N3.frac (913761751936694714800014559712732026878621763735) (6393433309152936600440051842762736066665538655597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH4 = N3.frac (352353739662234112540852) (3169672502250988583867259) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3169672502250988583867259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (913347615593276657205721691823248009523648379371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (352353739662234112540852 : Int) * (913347615593276657205721691823248009523648379371 : Int) = (59162334774008227756123984212002479281912052 : Int) * 288152045659180780351569 * 3169672502250988583867259 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH4) = N3.frac (59162334774008227756123984212002479281912052) (913347615593276657205721691823248009523648379371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (913347615593276657205721691823248009523648379371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6393433309152936600440051842762736066665538655597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 913347615593276657205721691823248009523648379371 + (59162334774008227756123984212002479281912052 : Int) * 7) * (6393433309152936600440051842762736066665538655597 : Int) = (913761751936694714800014559712732026878621763735 : Int) * 7 * 913347615593276657205721691823248009523648379371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH4)) = N3.frac (913761751936694714800014559712732026878621763735) (6393433309152936600440051842762736066665538655597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6393433309152936600440051842762736066665538655597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6393433309152936600440051842762736066665538655597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (913761751936694714800014559712732026878621763735 : Int) * 6393433309152936600440051842762736066665538655597 = (913761751936694714800014559712732026878621763735 : Int) * 6393433309152936600440051842762736066665538655597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH4)) = q11EdgeS001G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 3 2 q11EdgeS001G000082F01LogH4 q11EdgeS001G000082F01LogH3 q11EdgeS001G000082F01LogH4_exact hBridge32
theorem q11EdgeS001G000082F01LogH2_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 2 4 = q11EdgeS001G000082F01LogH2 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH2 = N3.frac (263292573940221198779729485653036509001618241451799398122188823976318624) (1315914919155688755018068343594508094312726854502714551573656132335415495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH3 = N3.frac (913761751936694714800014559712732026878621763735) (6393433309152936600440051842762736066665538655597) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6393433309152936600440051842762736066665538655597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263182983831137751003613668718901618862545370900542910314731226467083099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (913761751936694714800014559712732026878621763735 : Int) * (263182983831137751003613668718901618862545370900542910314731226467083099 : Int) = (21918021816689555223163386826978027814574110251297561491519501847105 : Int) * 288152045659180780351569 * 6393433309152936600440051842762736066665538655597 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH3) = N3.frac (21918021816689555223163386826978027814574110251297561491519501847105) (263182983831137751003613668718901618862545370900542910314731226467083099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263182983831137751003613668718901618862545370900542910314731226467083099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1315914919155688755018068343594508094312726854502714551573656132335415495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263182983831137751003613668718901618862545370900542910314731226467083099 + (21918021816689555223163386826978027814574110251297561491519501847105 : Int) * 5) * (1315914919155688755018068343594508094312726854502714551573656132335415495 : Int) = (263292573940221198779729485653036509001618241451799398122188823976318624 : Int) * 5 * 263182983831137751003613668718901618862545370900542910314731226467083099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH3)) = N3.frac (263292573940221198779729485653036509001618241451799398122188823976318624) (1315914919155688755018068343594508094312726854502714551573656132335415495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1315914919155688755018068343594508094312726854502714551573656132335415495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1315914919155688755018068343594508094312726854502714551573656132335415495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263292573940221198779729485653036509001618241451799398122188823976318624 : Int) * 1315914919155688755018068343594508094312726854502714551573656132335415495 = (263292573940221198779729485653036509001618241451799398122188823976318624 : Int) * 1315914919155688755018068343594508094312726854502714551573656132335415495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH3)) = q11EdgeS001G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 2 3 q11EdgeS001G000082F01LogH3 q11EdgeS001G000082F01LogH2 q11EdgeS001G000082F01LogH3_exact hBridge32
theorem q11EdgeS001G000082F01LogH1_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 1 5 = q11EdgeS001G000082F01LogH1 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH1 = N3.frac (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909) (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH2 = N3.frac (263292573940221198779729485653036509001618241451799398122188823976318624) (1315914919155688755018068343594508094312726854502714551573656132335415495) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1315914919155688755018068343594508094312726854502714551573656132335415495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (263292573940221198779729485653036509001618241451799398122188823976318624 : Int) * (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) = (44208423665075269487162931675841012698225457171870026210474267823664960800963009258667813024 : Int) * 288152045659180780351569 * 1315914919155688755018068343594508094312726854502714551573656132335415495 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH2) = N3.frac (44208423665075269487162931675841012698225457171870026210474267823664960800963009258667813024) (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 + (44208423665075269487162931675841012698225457171870026210474267823664960800963009258667813024 : Int) * 3) * (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) = (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909 : Int) * 3 * 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH2)) = N3.frac (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909) (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909 : Int) * 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 = (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909 : Int) * 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH2)) = q11EdgeS001G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 1 4 q11EdgeS001G000082F01LogH2 q11EdgeS001G000082F01LogH1 q11EdgeS001G000082F01LogH2_exact hBridge32
theorem q11EdgeS001G000082F01LogH0_exact : hsum (q11EdgeS001G000082F01LogY ^ 2) 0 6 = q11EdgeS001G000082F01LogH0 := by
  have hBridge1 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt2 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge6 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge8 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F01LogH0 = N3.frac (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004) (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F01LogH1 = N3.frac (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909) (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655) := rfl
  have hInt19 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (167906078790936555601 : Int) * (126438733713047479078580213711411075306747635945814911417771787732349774879393761478330597866909 : Int) * (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) = (21229831985049196177421268108073200950812591019956201978807822285024709751478766932769429569906017049322042276507309 : Int) * 288152045659180780351569 * 379183575868147211427279152339205702882148231465929124174683940393578329755778395407215790161655 := rfl
  have hBridge23 : ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH1) = N3.frac (21229831985049196177421268108073200950812591019956201978807822285024709751478766932769429569906017049322042276507309) (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 + (21229831985049196177421268108073200950812591019956201978807822285024709751478766932769429569906017049322042276507309 : Int) * 1) * (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) = (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004 : Int) * 1 * 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH1)) = N3.frac (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004) (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004 : Int) * 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 = (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004 : Int) * 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F01LogY ^ 2) * q11EdgeS001G000082F01LogH1)) = q11EdgeS001G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 0 5 q11EdgeS001G000082F01LogH1 q11EdgeS001G000082F01LogH0 q11EdgeS001G000082F01LogH1_exact hBridge32
theorem q11EdgeS001G000082F01LogP0_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F01LogP0 := by
  have hBridge1 : q11EdgeS001G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082F01LogP1_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F01LogP1 := by
  have hBridge1 : q11EdgeS001G000082F01LogP1 = N3.frac (167906078790936555601) (288152045659180780351569) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (167906078790936555601 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 1 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP0 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167906078790936555601 : Int) * 288152045659180780351569 = (167906078790936555601 : Int) * 288152045659180780351569 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP0 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 0 q11EdgeS001G000082F01LogP0 q11EdgeS001G000082F01LogP1 q11EdgeS001G000082F01LogP0_exact hBridge19
theorem q11EdgeS001G000082F01LogP2_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F01LogP2 := by
  have hBridge1 : q11EdgeS001G000082F01LogP2 = N3.frac (28192451294948194621166320741973764471201) (83031601417570605200520153802113455411240761761) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP1 = N3.frac (167906078790936555601) (288152045659180780351569) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83031601417570605200520153802113455411240761761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167906078790936555601 : Int) * (167906078790936555601 : Int) * (83031601417570605200520153802113455411240761761 : Int) = (28192451294948194621166320741973764471201 : Int) * 288152045659180780351569 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP1 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (28192451294948194621166320741973764471201) (83031601417570605200520153802113455411240761761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83031601417570605200520153802113455411240761761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83031601417570605200520153802113455411240761761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28192451294948194621166320741973764471201 : Int) * 83031601417570605200520153802113455411240761761 = (28192451294948194621166320741973764471201 : Int) * 83031601417570605200520153802113455411240761761 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP1 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 1 q11EdgeS001G000082F01LogP1 q11EdgeS001G000082F01LogP2 q11EdgeS001G000082F01LogP1_exact hBridge19
theorem q11EdgeS001G000082F01LogP3_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F01LogP3 := by
  have hBridge1 : q11EdgeS001G000082F01LogP3 = N3.frac (4733683948439212893196009886873549548257835796837348099746801) (23925725802830704636692151701718328987504124627322082755884656951553009) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP2 = N3.frac (28192451294948194621166320741973764471201) (83031601417570605200520153802113455411240761761) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (83031601417570605200520153802113455411240761761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23925725802830704636692151701718328987504124627322082755884656951553009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28192451294948194621166320741973764471201 : Int) * (167906078790936555601 : Int) * (23925725802830704636692151701718328987504124627322082755884656951553009 : Int) = (4733683948439212893196009886873549548257835796837348099746801 : Int) * 83031601417570605200520153802113455411240761761 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP2 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (4733683948439212893196009886873549548257835796837348099746801) (23925725802830704636692151701718328987504124627322082755884656951553009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23925725802830704636692151701718328987504124627322082755884656951553009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23925725802830704636692151701718328987504124627322082755884656951553009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4733683948439212893196009886873549548257835796837348099746801 : Int) * 23925725802830704636692151701718328987504124627322082755884656951553009 = (4733683948439212893196009886873549548257835796837348099746801 : Int) * 23925725802830704636692151701718328987504124627322082755884656951553009 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP2 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 2 q11EdgeS001G000082F01LogP2 q11EdgeS001G000082F01LogP3 q11EdgeS001G000082F01LogP2_exact hBridge19
theorem q11EdgeS001G000082F01LogP4_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F01LogP4 := by
  have hBridge1 : q11EdgeS001G000082F01LogP4 = N3.frac (794814310018026135785827631022163335067151883746826098758409464205255363158382401) (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP3 = N3.frac (4733683948439212893196009886873549548257835796837348099746801) (23925725802830704636692151701718328987504124627322082755884656951553009) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (23925725802830704636692151701718328987504124627322082755884656951553009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4733683948439212893196009886873549548257835796837348099746801 : Int) * (167906078790936555601 : Int) * (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 : Int) = (794814310018026135785827631022163335067151883746826098758409464205255363158382401 : Int) * 23925725802830704636692151701718328987504124627322082755884656951553009 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP3 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (794814310018026135785827631022163335067151883746826098758409464205255363158382401) (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794814310018026135785827631022163335067151883746826098758409464205255363158382401 : Int) * 6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 = (794814310018026135785827631022163335067151883746826098758409464205255363158382401 : Int) * 6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP3 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 3 q11EdgeS001G000082F01LogP3 q11EdgeS001G000082F01LogP4 q11EdgeS001G000082F01LogP3_exact hBridge19
theorem q11EdgeS001G000082F01LogP5_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F01LogP5 := by
  have hBridge1 : q11EdgeS001G000082F01LogP5 = N3.frac (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001) (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP4 = N3.frac (794814310018026135785827631022163335067151883746826098758409464205255363158382401) (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794814310018026135785827631022163335067151883746826098758409464205255363158382401 : Int) * (167906078790936555601 : Int) * (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 : Int) = (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001 : Int) * 6894246833966312935041439133440103688766331481198711348630617098065060541014152643767559821121 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP4 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001) (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001 : Int) * 1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 = (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001 : Int) * 1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP4 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 4 q11EdgeS001G000082F01LogP4 q11EdgeS001G000082F01LogP5 q11EdgeS001G000082F01LogP4_exact hBridge19
theorem q11EdgeS001G000082F01LogP6_exact : (q11EdgeS001G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F01LogP6 := by
  have hBridge1 : q11EdgeS001G000082F01LogP6 = N3.frac (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601) (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081) := rfl
  have hBridge2 : q11EdgeS001G000082F01LogP5 = N3.frac (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001) (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849) := rfl
  have hBridge3 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hInt4 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge8 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge10 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge9.trans hBridge8
  have hInt11 : (1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133454154162050570469336745568201008578288742559885484158398611520694459268094259595256646877756378001 : Int) * (167906078790936555601 : Int) * (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 : Int) = (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601 : Int) * 1986591328486723541292390965459201615493217291001559163743632540718144598652614978966345267217417194844918493131688849 * 288152045659180780351569 := rfl
  have hBridge15 : (q11EdgeS001G000082F01LogP5 * (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601) (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601 : Int) * 572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 = (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601 : Int) * 572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 := rfl
  have hBridge19 : (q11EdgeS001G000082F01LogP5 * (q11EdgeS001G000082F01LogY ^ 2)) = q11EdgeS001G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01LogY ^ 2) 5 q11EdgeS001G000082F01LogP5 q11EdgeS001G000082F01LogP6 q11EdgeS001G000082F01LogP5_exact hBridge19
def q11EdgeS001G000082F01LogPositive : QI := ⟨((1497700313067 : Rat) / 549755813888), ((2995400626137 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F01LogPositive_exact : logPos q11EdgeS001G000082F01LogArgument q11EdgeS001G000082F01LogK = q11EdgeS001G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082F01LogArgument q11EdgeS001G000082F01LogK q11EdgeS001G000082F01LogDown q11EdgeS001G000082F01LogUp q11EdgeS001G000082F01LogY q11EdgeS001G000082F01LogH0 q11EdgeS001G000082F01LogP6 q11EdgeS001G000082F01LogPositive
    q11EdgeS001G000082F01LogDown_exact q11EdgeS001G000082F01LogUp_exact q11EdgeS001G000082F01LogY_exact q11EdgeS001G000082F01LogH0_exact q11EdgeS001G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01LogDown = N3.frac (261920049143) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082F01LogUp = N3.frac (1047680196573) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082F01LogY = N3.frac (-12957857801) (536797956087) := rfl
  have hBridge7 : q11EdgeS001G000082F01LogH0 = N3.frac (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004) (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695) := rfl
  have hBridge8 : q11EdgeS001G000082F01LogP6 = N3.frac (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601) (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (261920049143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261920049142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (536797956087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536797956086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12957857801 : Int) * 1 < (0 : Int) * 536797956087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12957857800 rfl
  have hBridge16 : q11EdgeS001G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082F01LogY) = N3.frac (12957857801) (536797956087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12957857801) (536797956087))
  have hInt18 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12957857801 : Int) * (109283752898754843967258924368364162053077763596105710207878597561782977635645302610081759126527851733519839164519394004 : Int) * (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) = (-1416083330021686818087683841713476554868301875073432190237805017076889136225055020095053583745481869628961421106232952010524025204 : Int) * 536797956087 * 109262523066769794771081503100256088852126951005085754005899789739497952925893823843148989696957945716470517122242886695 := rfl
  have hBridge22 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0) = N3.frac (-1416083330021686818087683841713476554868301875073432190237805017076889136225055020095053583745481869628961421106232952010524025204) (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1416083330021686818087683841713476554868301875073432190237805017076889136225055020095053583745481869628961421106232952010524025204 : Int) * (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) = (-2832166660043373636175367683426953109736603750146864380475610034153778272450110040190107167490963739257922842212465904021048050408 : Int) * 1 * 58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) = N3.frac (-2832166660043373636175367683426953109736603750146864380475610034153778272450110040190107167490963739257922842212465904021048050408) (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307284812648910174873594578481068875908337646888219461458734310604451303656125239040596525443529833663594116592450934231975922411841200517277060173441047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12957857801 : Int) * (22407763723711056748746088803834844392720626073708003765317081934327470584195410007985076100347655508726770596920309733601 : Int) * (307284812648910174873594578481068875908337646888219461458734310604451303656125239040596525443529833663594116592450934231975922411841200517277060173441047 : Int) = (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 536797956087 * 572440355192238965924582969994822702936648424445064482570447232889281706569608716187139444203190486846631256987860093256450652912936936954081 := rfl
  have hBridge32 : ((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) = N3.frac (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401) (307284812648910174873594578481068875908337646888219461458734310604451303656125239040596525443529833663594116592450934231975922411841200517277060173441047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (536797956087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12957857801 : Int) * (-12957857801 : Int) * (288152045659180780351569 : Int) = (167906078790936555601 : Int) * 536797956087 * 536797956087 := rfl
  have hBridge37 : (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) = N3.frac (167906078790936555601) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082F01LogY ^ 2) = (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogY) := pow_two q11EdgeS001G000082F01LogY
  have hBridge39 : (q11EdgeS001G000082F01LogY ^ 2) = N3.frac (167906078790936555601) (288152045659180780351569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 288152045659180780351569 - (167906078790936555601 : Int) * 1) * (288152045659180780351569 : Int) = (287984139580389843795968 : Int) * 1 * 288152045659180780351569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2)) = N3.frac (287984139580389843795968) (288152045659180780351569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (307284812648910174873594578481068875908337646888219461458734310604451303656125239040596525443529833663594116592450934231975922411841200517277060173441047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (288152045659180780351569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (307105757914643560002675175463775863040622838746540078223636672483386050910881658416607428742953779714323175706215825976233842828524886027088577517584384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (287984139580389843795968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 288152045659180780351569 * (307105757914643560002675175463775863040622838746540078223636672483386050910881658416607428742953779714323175706215825976233842828524886027088577517584384 : Int) = (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 307284812648910174873594578481068875908337646888219461458734310604451303656125239040596525443529833663594116592450934231975922411841200517277060173441047 * (287984139580389843795968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))) = N3.frac (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401) (307105757914643560002675175463775863040622838746540078223636672483386050910881658416607428742953779714323175706215825976233842828524886027088577517584384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (307105757914643560002675175463775863040622838746540078223636672483386050910881658416607428742953779714323175706215825976233842828524886027088577517584384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * (153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 : Int) = (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 1 * 307105757914643560002675175463775863040622838746540078223636672483386050910881658416607428742953779714323175706215825976233842828524886027088577517584384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2)))) = N3.frac (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401) (153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047680196573 : Int) * 274877906944 - (261920049143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047680196572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (261920049143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1047680196572 : Int) = (1 : Int) * 1099511627776 * (261920049143 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) / q11EdgeS001G000082F01LogDown) = N3.frac (1) (1047680196572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2832166660043373636175367683426953109736603750146864380475610034153778272450110040190107167490963739257922842212465904021048050408 : Int) * 153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 - (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465) * (8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560 : Int) = (-407809539370428712363961886514214205590666340877920603798546896324537743986559691510394768377812378795273848526633793442927543548715112450918677497504527 : Int) * 58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 * 153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) = N3.frac (-407809539370428712363961886514214205590666340877920603798546896324537743986559691510394768377812378795273848526633793442927543548715112450918677497504527) (8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-407809539370428712363961886514214205590666340877920603798546896324537743986559691510394768377812378795273848526633793442927543548715112450918677497504527 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560) * (805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000 : Int) = (2194198073022671080900765455870744942137949882888939188080197576464459483439803528696833673117325335465311477125315232022799198555684621315005251038909180161724352102433 : Int) * 8445408342652697900073567325253836233617128065529852151150008493293116400049245606456704290431228942143887331920935214346430677784434365744935881733570560 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogK : Rat) * L2.lo)) = N3.frac (2194198073022671080900765455870744942137949882888939188080197576464459483439803528696833673117325335465311477125315232022799198555684621315005251038909180161724352102433) (805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2832166660043373636175367683426953109736603750146864380475610034153778272450110040190107167490963739257922842212465904021048050408 : Int) * 153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 + (290356615970254125361693203775010097129836072182801257586551323381281384398014520880362890638468526745815807956841262056877949671401 : Int) * 58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465) * (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) = (-135936513123476237444007552919162083933626696154223164371421642794809868550679681979484605364676927166144643518800751833629268224487524541554034344550139 : Int) * 58651899059150716862465010918709222342098413282177223092528279671505555304140346016579204947146046782195670402815918703050726562465 * 153552878957321780001337587731887931520311419373270039111818336241693025455440829208303714371476889857161587853107912988116921414262443013544288758792192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) = N3.frac (-135936513123476237444007552919162083933626696154223164371421642794809868550679681979484605364676927166144643518800751833629268224487524541554034344550139) (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047680196572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-135936513123476237444007552919162083933626696154223164371421642794809868550679681979484605364676927166144643518800751833629268224487524541554034344550139 : Int) * 1047680196572 + (1 : Int) * 2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520) * (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) = (-135936513120789218902062534268930159113998546559632175474776915404319149157140930159606182756300057203033457604505109812798446708351016744062560465673979 : Int) * 2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 * 1047680196572 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) / q11EdgeS001G000082F01LogDown)) = N3.frac (-135936513120789218902062534268930159113998546559632175474776915404319149157140930159606182756300057203033457604505109812798446708351016744062560465673979) (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-135936513120789218902062534268930159113998546559632175474776915404319149157140930159606182756300057203033457604505109812798446708351016744062560465673979 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520) * (268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000 : Int) = (731399357674479947692793728625909710067793348137587305803696225540214232705227253725460667353815539653165968807741445767354795996303602151112435021253352242647250042869 : Int) * 2815136114217565966691189108417945411205709355176617383716669497764372133349748535485568096810409647381295777306978404782143559261478121914978627244523520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) / q11EdgeS001G000082F01LogDown)) + ((q11EdgeS001G000082F01LogK : Rat) * L2.hi)) = N3.frac (731399357674479947692793728625909710067793348137587305803696225540214232705227253725460667353815539653165968807741445767354795996303602151112435021253352242647250042869) (268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995400626134 : Int) * 805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000 ≤ (2194198073022671080900765455870744942137949882888939188080197576464459483439803528696833673117325335465311477125315232022799198555684621315005251038909180161724352102433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784285745411163280669491581227301358367122034405639373742002987386660545493535423369497024252475390832761731920757967220809699789315893126250886343189311165075719979008 rfl
  have hInt115 : (2194198073022671080900765455870744942137949882888939188080197576464459483439803528696833673117325335465311477125315232022799198555684621315005251038909180161724352102433 : Int) * 1099511627776 < ((2995400626134 : Int)+1) * 805416902795095243460995419049628852235520178368554320445061539964019432072567520757360867541430372442616208259671708521502559450572430204862201856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21131157383931962791503837822327493868398143962914946703058552577358886579032097387863843288954981609854476338913741300692859661256537078611315512810688834924280020991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogK : Rat) * L2.lo))) = N3.frac (2995400626134) 1099511627776 := root129_rdn_cert (2995400626134 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995400626137 : Int)-1) * 268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000 < (731399357674479947692793728625909710067793348137587305803696225540214232705227253725460667353815539653165968807741445767354795996303602151112435021253352242647250042869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6238297701288841449737737214290981533671802114554528722778035673983105767445389488754349942965518700235498099346015025774087174129162392628710537778022004979971129343 rfl
  have hInt119 : (731399357674479947692793728625909710067793348137587305803696225540214232705227253725460667353815539653165968807741445767354795996303602151112435021253352242647250042869 : Int) * 1099511627776 ≤ (2995400626137 : Int) * 268472300931698414486998473016542950745173392789518106815020513321339810690855840252453622513810124147538736086557236173834186483524143401620733952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262234003230409573037260735802251969211501590674963578092242477647356704923410450763699272570844605447303237987211221148060099309394981008992023414221977995020028870656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) / q11EdgeS001G000082F01LogDown)) + ((q11EdgeS001G000082F01LogK : Rat) * L2.hi))) = N3.frac (2995400626137) 1099511627776 := root129_rup_cert (2995400626137 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082F01LogPositive.lo = N3.frac (1497700313067) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G000082F01LogPositive.hi = N3.frac (2995400626137) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995400626134 : Int) * 549755813888 = (1497700313067 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogK : Rat) * L2.lo))) = q11EdgeS001G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995400626137 : Int) * 1099511627776 = (2995400626137 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082F01LogY * q11EdgeS001G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F01LogY) * q11EdgeS001G000082F01LogP6) / ((1 : Rat) - (q11EdgeS001G000082F01LogY ^ 2))))) + ((q11EdgeS001G000082F01LogUp - q11EdgeS001G000082F01LogDown) / q11EdgeS001G000082F01LogDown)) + ((q11EdgeS001G000082F01LogK : Rat) * L2.hi))) = q11EdgeS001G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082F01LogValue : QI := ⟨((1497700313067 : Rat) / 549755813888), ((2995400626137 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F01LogValue_exact : logI q11EdgeS001G000082F01LogArgument = q11EdgeS001G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082F01LogArgument q11EdgeS001G000082F01LogK q11EdgeS001G000082F01LogPositive q11EdgeS001G000082F01LogValue q11EdgeS001G000082F01LogK_exact q11EdgeS001G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01LogArgument = N3.frac (23867513009342995606725185516622309936501481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (23867513009342995606725185516622309936501481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23867513009342995606725185516622309936501480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F01LogPositive.lo = N3.frac (1497700313067) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G000082F01LogPositive.hi = N3.frac (2995400626137) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082F01LogValue.lo = N3.frac (1497700313067) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G000082F01LogValue.hi = N3.frac (2995400626137) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497700313067 : Int) * 549755813888 = (1497700313067 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G000082F01LogPositive.lo = q11EdgeS001G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995400626137 : Int) * 1099511627776 = (2995400626137 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082F01LogPositive.hi = q11EdgeS001G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082F01AtanMagnitude : Rat := ((4884629103849593088941 : Rat) / 88946765925000000000)
def q11EdgeS001G000082F01AtanReduced : Rat := ((88946765925000000000 : Rat) / 4884629103849593088941)
def q11EdgeS001G000082F01AtanRatio : Rat := ((88946765925000000000 : Rat) / 4884629103849593088941)
def q11EdgeS001G000082F01AtanDown : Rat := ((10010791127 : Rat) / 549755813888)
def q11EdgeS001G000082F01AtanUp : Rat := ((20021582255 : Rat) / 1099511627776)
def q11EdgeS001G000082F01AtanIndex : Nat := 0
theorem q11EdgeS001G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082F01AtanArgument = q11EdgeS001G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082F01AtanArgument = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (4884629103849593088941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884629103849593088941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082F01AtanMagnitude = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884629103849593088941 : Int) * 88946765925000000000 = (4884629103849593088941 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082F01AtanArgument = q11EdgeS001G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082F01AtanMagnitude = q11EdgeS001G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G000082F01AtanMagnitude = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (4884629103849593088941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4795682337924593088940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (4884629103849593088941 : Int) = (88946765925000000000 : Int) * 1 * (4884629103849593088941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082F01AtanMagnitude) = N3.frac (88946765925000000000) (4884629103849593088941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082F01AtanReduced = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hInt14 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 4884629103849593088941 = (88946765925000000000 : Int) * 4884629103849593088941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082F01AtanMagnitude) = q11EdgeS001G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082F01AtanIndex_exact : atIdx q11EdgeS001G000082F01AtanReduced = q11EdgeS001G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G000082F01AtanReduced = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4884629103849593088941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884629103849593088940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 4884629103849593088941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4173054976449593088940 rfl
  have hBridge13 : q11EdgeS001G000082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082F01AtanIndex]
theorem q11EdgeS001G000082F01AtanRatio_exact : (q11EdgeS001G000082F01AtanReduced - (q11EdgeS001G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082F01AtanReduced * ((q11EdgeS001G000082F01AtanIndex : Rat) / 4)) = q11EdgeS001G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G000082F01AtanReduced = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 4884629103849593088941) * (4884629103849593088941 : Int) = (88946765925000000000 : Int) * 4884629103849593088941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082F01AtanReduced - ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (4884629103849593088941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884629103849593088941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082F01AtanReduced * ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082F01AtanReduced * ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (4884629103849593088941 : Int) = (88946765925000000000 : Int) * 4884629103849593088941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F01AtanReduced - ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F01AtanReduced * ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (4884629103849593088941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082F01AtanRatio = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hInt35 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4884629103849593088941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 4884629103849593088941 = (88946765925000000000 : Int) * 4884629103849593088941 := rfl
  have hBridge38 : ((q11EdgeS001G000082F01AtanReduced - ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F01AtanReduced * ((q11EdgeS001G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082F01AtanDown_exact : rdn q11EdgeS001G000082F01AtanRatio = q11EdgeS001G000082F01AtanDown := by
  have hBridge1 : q11EdgeS001G000082F01AtanRatio = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hInt2 : 0 < (4884629103849593088941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20021582254 : Int) * 4884629103849593088941 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4600664258137830746986 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((20021582254 : Int)+1) * 4884629103849593088941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283964845711762341954 rfl
  have hBridge5 : (rdn q11EdgeS001G000082F01AtanRatio) = N3.frac (20021582254) 1099511627776 := root129_rdn_cert (20021582254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20021582254 : Int) * 549755813888 = (10010791127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082F01AtanRatio) = q11EdgeS001G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082F01AtanUp_exact : rup q11EdgeS001G000082F01AtanRatio = q11EdgeS001G000082F01AtanUp := by
  have hBridge1 : q11EdgeS001G000082F01AtanRatio = N3.frac (88946765925000000000) (4884629103849593088941) := rfl
  have hInt2 : 0 < (4884629103849593088941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20021582255 : Int)-1) * 4884629103849593088941 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4600664258137830746985 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (20021582255 : Int) * 4884629103849593088941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283964845711762341955 rfl
  have hBridge5 : (rup q11EdgeS001G000082F01AtanRatio) = N3.frac (20021582255) 1099511627776 := root129_rup_cert (20021582255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F01AtanUp = N3.frac (20021582255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20021582255 : Int) * 1099511627776 = (20021582255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082F01AtanRatio) = q11EdgeS001G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082F01AtanH0 : Rat := ((8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G000082F01AtanH1 : Rat := ((9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G000082F01AtanH2 : Rat := ((19127110757191685837668611572219332422934311203796613251463346708497309237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G000082F01AtanH3 : Rat := ((9040709806212265195919544083820481266253580926495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G000082F01AtanH4 : Rat := ((3323644060489334433070823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F01AtanP1 : Rat := ((100215938988421930129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G000082F01AtanP2 : Rat := ((10043234427331106712274303963937757956641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G000082F01AtanP3 : Rat := ((1006492168615832853149299971750975566567135474981924313536689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G000082F01AtanP4 : Rat := ((100866557762328782992557777731077613101911366843396446966346206921809503636002881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G000082F01AtanP5 : Rat := ((10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G000082F01AtanP6 : Rat := ((1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G000082F01AtanH6_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 6 0 = q11EdgeS001G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082F01AtanH5_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 5 1 = q11EdgeS001G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-100215938988421930129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH6)) = q11EdgeS001G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 5 0 q11EdgeS001G000082F01AtanH6 q11EdgeS001G000082F01AtanH5 q11EdgeS001G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a65a7ae83986d840 : q11EdgeS001G000082F01AtanH4 = N3.frac (3323644060489334433070823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanH4_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 4 2 = q11EdgeS001G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH4 = N3.frac (3323644060489334433070823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a65a7ae83986d840
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-100215938988421930129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-100215938988421930129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH5) = N3.frac (-100215938988421930129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-100215938988421930129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323644060489334433070823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH5)) = N3.frac (3323644060489334433070823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323644060489334433070823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323644060489334433070823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH5)) = q11EdgeS001G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 4 1 q11EdgeS001G000082F01AtanH5 q11EdgeS001G000082F01AtanH4 q11EdgeS001G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_576d55b81a494482 : q11EdgeS001G000082F01AtanH3 = N3.frac (9040709806212265195919544083820481266253580926495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanH3_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 3 3 = q11EdgeS001G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH3 = N3.frac (9040709806212265195919544083820481266253580926495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_576d55b81a494482
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH4 = N3.frac (3323644060489334433070823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a65a7ae83986d840
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-100215938988421930129 : Int) * (3323644060489334433070823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-333082110385230066536545515931416838214526167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH4) = N3.frac (-333082110385230066536545515931416838214526167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-333082110385230066536545515931416838214526167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040709806212265195919544083820481266253580926495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH4)) = N3.frac (9040709806212265195919544083820481266253580926495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040709806212265195919544083820481266253580926495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040709806212265195919544083820481266253580926495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH4)) = q11EdgeS001G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 3 2 q11EdgeS001G000082F01AtanH4 q11EdgeS001G000082F01AtanH3 q11EdgeS001G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e80bfdb08e53eb6 : q11EdgeS001G000082F01AtanH2 = N3.frac (19127110757191685837668611572219332422934311203796613251463346708497309237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanH2_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 2 4 = q11EdgeS001G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH2 = N3.frac (19127110757191685837668611572219332422934311203796613251463346708497309237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e80bfdb08e53eb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH3 = N3.frac (9040709806212265195919544083820481266253580926495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_576d55b81a494482
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-100215938988421930129 : Int) * (9040709806212265195919544083820481266253580926495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-906023222351396220106335602516426252032573411939655889434087974867855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH3) = N3.frac (-906023222351396220106335602516426252032573411939655889434087974867855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-906023222351396220106335602516426252032573411939655889434087974867855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127110757191685837668611572219332422934311203796613251463346708497309237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH3)) = N3.frac (19127110757191685837668611572219332422934311203796613251463346708497309237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127110757191685837668611572219332422934311203796613251463346708497309237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127110757191685837668611572219332422934311203796613251463346708497309237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH3)) = q11EdgeS001G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 2 3 q11EdgeS001G000082F01AtanH3 q11EdgeS001G000082F01AtanH2 q11EdgeS001G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a80eed42146b9595 : q11EdgeS001G000082F01AtanH1 = N3.frac (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanH1_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 1 5 = q11EdgeS001G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH1 = N3.frac (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a80eed42146b9595
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH2 = N3.frac (19127110757191685837668611572219332422934311203796613251463346708497309237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e80bfdb08e53eb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-100215938988421930129 : Int) * (19127110757191685837668611572219332422934311203796613251463346708497309237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1916841364667510774437840425167418364190792539276988784054427105776010002972848827238520301573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH2) = N3.frac (-1916841364667510774437840425167418364190792539276988784054427105776010002972848827238520301573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1916841364667510774437840425167418364190792539276988784054427105776010002972848827238520301573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH2)) = N3.frac (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH2)) = q11EdgeS001G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 1 4 q11EdgeS001G000082F01AtanH2 q11EdgeS001G000082F01AtanH1 q11EdgeS001G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_655e1a54eeff6c80 : q11EdgeS001G000082F01AtanH0 = N3.frac (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanH0_exact : hsum (-q11EdgeS001G000082F01AtanDown ^ 2) 0 6 = q11EdgeS001G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge8 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (-100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F01AtanH0 = N3.frac (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_655e1a54eeff6c80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F01AtanH1 = N3.frac (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a80eed42146b9595
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-100215938988421930129 : Int) * (9635055918356626025031226497956991536190980001687027500625449701935879393421401507721672457869307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-965586176064061263336616780200812953064258857440312253434506426900234318352666439213481071612664270546085859767650603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH1) = N3.frac (-965586176064061263336616780200812953064258857440312253434506426900234318352666439213481071612664270546085859767650603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-965586176064061263336616780200812953064258857440312253434506426900234318352666439213481071612664270546085859767650603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH1)) = N3.frac (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F01AtanDown ^ 2)) * q11EdgeS001G000082F01AtanH1)) = q11EdgeS001G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F01AtanDown ^ 2) 0 5 q11EdgeS001G000082F01AtanH1 q11EdgeS001G000082F01AtanH0 q11EdgeS001G000082F01AtanH1_exact hBridge33
theorem q11EdgeS001G000082F01AtanP0_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3d59e28ad406c78 : q11EdgeS001G000082F01AtanP1 = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP1_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP1 = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3d59e28ad406c78
  have hBridge2 : q11EdgeS001G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP0 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100215938988421930129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (100215938988421930129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP0 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 0 q11EdgeS001G000082F01AtanP0 q11EdgeS001G000082F01AtanP1 q11EdgeS001G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4a24d5e9eefd4f5 : q11EdgeS001G000082F01AtanP2 = N3.frac (10043234427331106712274303963937757956641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP2_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP2 = N3.frac (10043234427331106712274303963937757956641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4a24d5e9eefd4f5
  have hBridge2 : q11EdgeS001G000082F01AtanP1 = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3d59e28ad406c78
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100215938988421930129 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10043234427331106712274303963937757956641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP1 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (10043234427331106712274303963937757956641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10043234427331106712274303963937757956641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10043234427331106712274303963937757956641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP1 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 1 q11EdgeS001G000082F01AtanP1 q11EdgeS001G000082F01AtanP2 q11EdgeS001G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_618eb2deeb8ba02b : q11EdgeS001G000082F01AtanP3 = N3.frac (1006492168615832853149299971750975566567135474981924313536689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP3_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP3 = N3.frac (1006492168615832853149299971750975566567135474981924313536689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_618eb2deeb8ba02b
  have hBridge2 : q11EdgeS001G000082F01AtanP2 = N3.frac (10043234427331106712274303963937757956641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4a24d5e9eefd4f5
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10043234427331106712274303963937757956641 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1006492168615832853149299971750975566567135474981924313536689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP2 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (1006492168615832853149299971750975566567135474981924313536689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1006492168615832853149299971750975566567135474981924313536689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1006492168615832853149299971750975566567135474981924313536689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP2 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 2 q11EdgeS001G000082F01AtanP2 q11EdgeS001G000082F01AtanP3 q11EdgeS001G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7af733a4747c0e60 : q11EdgeS001G000082F01AtanP4 = N3.frac (100866557762328782992557777731077613101911366843396446966346206921809503636002881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP4_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP4 = N3.frac (100866557762328782992557777731077613101911366843396446966346206921809503636002881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7af733a4747c0e60
  have hBridge2 : q11EdgeS001G000082F01AtanP3 = N3.frac (1006492168615832853149299971750975566567135474981924313536689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_618eb2deeb8ba02b
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1006492168615832853149299971750975566567135474981924313536689 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (100866557762328782992557777731077613101911366843396446966346206921809503636002881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP3 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (100866557762328782992557777731077613101911366843396446966346206921809503636002881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100866557762328782992557777731077613101911366843396446966346206921809503636002881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (100866557762328782992557777731077613101911366843396446966346206921809503636002881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP3 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 3 q11EdgeS001G000082F01AtanP3 q11EdgeS001G000082F01AtanP4 q11EdgeS001G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8dafe819b353b2e : q11EdgeS001G000082F01AtanP5 = N3.frac (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP5_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP5 = N3.frac (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8dafe819b353b2e
  have hBridge2 : q11EdgeS001G000082F01AtanP4 = N3.frac (100866557762328782992557777731077613101911366843396446966346206921809503636002881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7af733a4747c0e60
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100866557762328782992557777731077613101911366843396446966346206921809503636002881 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP4 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP4 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 4 q11EdgeS001G000082F01AtanP4 q11EdgeS001G000082F01AtanP5 q11EdgeS001G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7abbefb9911487cc : q11EdgeS001G000082F01AtanP6 = N3.frac (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanP6_exact : (q11EdgeS001G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G000082F01AtanP6 = N3.frac (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7abbefb9911487cc
  have hBridge2 : q11EdgeS001G000082F01AtanP5 = N3.frac (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8dafe819b353b2e
  have hBridge3 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10010791127 : Int) * (10010791127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (100215938988421930129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F01AtanDown ^ 2) = (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanDown) := pow_two q11EdgeS001G000082F01AtanDown
  have hBridge10 : (q11EdgeS001G000082F01AtanDown ^ 2) = N3.frac (100215938988421930129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10108436798681677760906907645911002055311845870366606033034129747827936616689408659270789092624701649 : Int) * (100215938988421930129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F01AtanP5 * (q11EdgeS001G000082F01AtanDown ^ 2)) = N3.frac (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F01AtanP5 * (q11EdgeS001G000082F01AtanDown ^ 2)) = q11EdgeS001G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F01AtanDown ^ 2) 5 q11EdgeS001G000082F01AtanP5 q11EdgeS001G000082F01AtanP6 q11EdgeS001G000082F01AtanP5_exact hBridge19
def q11EdgeS001G000082F01AtanSeries : QI := ⟨((343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Rat) / (45045 * 2 ^ 507)), ((343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G000082F01AtanShifted : QI := ⟨((343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Rat) / (45045 * 2 ^ 507)), ((343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G000082F01AtanPositive : QI := ⟨((558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G000082F01AtanValue : QI := ⟨((1707089456447 : Rat) / 1099511627776), ((1707089456449 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a866dfce58e0da8c : q11EdgeS001G000082F01AtanSeries.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbe2055fc827138c : q11EdgeS001G000082F01AtanSeries.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanSeries_exact : atser q11EdgeS001G000082F01AtanRatio = q11EdgeS001G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082F01AtanRatio q11EdgeS001G000082F01AtanDown q11EdgeS001G000082F01AtanUp q11EdgeS001G000082F01AtanH0 q11EdgeS001G000082F01AtanP6 q11EdgeS001G000082F01AtanSeries
    q11EdgeS001G000082F01AtanDown_exact q11EdgeS001G000082F01AtanUp_exact q11EdgeS001G000082F01AtanH0_exact q11EdgeS001G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01AtanDown = N3.frac (10010791127) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G000082F01AtanUp = N3.frac (20021582255) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082F01AtanH0 = N3.frac (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_655e1a54eeff6c80
  have hBridge7 : q11EdgeS001G000082F01AtanP6 = N3.frac (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7abbefb9911487cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10010791127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10010791127 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10010791127 : Int) * (8736823307936375648851663315827646984461418721760977140830779038898631025728868758748014203611666228234731737270671865557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (87462513249256258026063098861278807093334677413636471776278592211104003324813468077822124218385639631297809348694537109046552512739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) = N3.frac (87462513249256258026063098861278807093334677413636471776278592211104003324813468077822124218385639631297809348694537109046552512739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10010791127 : Int) * (1013026485485002111362979215517963572353104862478036539662492958690810590125980699509763866025632822325669924527349082721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) = N3.frac (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat)) = N3.frac (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((87462513249256258026063098861278807093334677413636471776278592211104003324813468077822124218385639631297809348694537109046552512739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) - ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat))) = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((87462513249256258026063098861278807093334677413636471776278592211104003324813468077822124218385639631297809348694537109046552512739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10141196552309253428008778206992650439221684668195683423635068085561944192070801398825597359874621812297783984789145866134975816567 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (343640994175090576936279181098729127260853235239044551944886132145033926719813386051002533504092837208376610343414302415438728382548548584113384214375826863 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) + ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat))) = N3.frac (343640994175090576936279181098729127260853235239044551944886132145033926719813386051002533504092837208376610343414302415438728382548548584113384214375826863) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20021582255 : Int) * 549755813888 - (10010791127 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G000082F01AtanUp - q11EdgeS001G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((343640994175090576936279181098729127260853235239044551944886132145033926719813386051002533504092837208376610343414302415438728382548548584113384214375826863 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) + ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F01AtanUp - q11EdgeS001G000082F01AtanDown)) = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082F01AtanSeries.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a866dfce58e0da8c
  have hBridge52 : q11EdgeS001G000082F01AtanSeries.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbe2055fc827138c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) - ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat))) = q11EdgeS001G000082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanH0) + ((q11EdgeS001G000082F01AtanDown * q11EdgeS001G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F01AtanUp - q11EdgeS001G000082F01AtanDown)) = q11EdgeS001G000082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b794f2d775af195 : q11EdgeS001G000082F01AtanShifted.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe2fb07fbae88a46 : q11EdgeS001G000082F01AtanShifted.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanShifted_exact : atanS q11EdgeS001G000082F01AtanReduced = q11EdgeS001G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082F01AtanReduced q11EdgeS001G000082F01AtanRatio q11EdgeS001G000082F01AtanIndex q11EdgeS001G000082F01AtanSeries q11EdgeS001G000082F01AtanShifted
    q11EdgeS001G000082F01AtanIndex_exact q11EdgeS001G000082F01AtanRatio_exact q11EdgeS001G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01AtanSeries.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a866dfce58e0da8c
  have hBridge5 : q11EdgeS001G000082F01AtanSeries.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbe2055fc827138c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082F01AtanSeries.lo) = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082F01AtanSeries.hi) = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082F01AtanShifted.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b794f2d775af195
  have hBridge17 : q11EdgeS001G000082F01AtanShifted.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe2fb07fbae88a46
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082F01AtanSeries.lo) = q11EdgeS001G000082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082F01AtanSeries.hi) = q11EdgeS001G000082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ae3ba92cf05eb765 : q11EdgeS001G000082F01AtanPositive.lo = N3.frac (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e5da9af746d1cd0 : q11EdgeS001G000082F01AtanPositive.hi = N3.frac (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F01AtanPositive_exact : atanP q11EdgeS001G000082F01AtanMagnitude = q11EdgeS001G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082F01AtanMagnitude q11EdgeS001G000082F01AtanReduced q11EdgeS001G000082F01AtanShifted q11EdgeS001G000082F01AtanPositive
    q11EdgeS001G000082F01AtanReduced_exact q11EdgeS001G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01AtanMagnitude = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (4884629103849593088941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4795682337924593088940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082F01AtanShifted.lo = N3.frac (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b794f2d775af195
  have hBridge24 : q11EdgeS001G000082F01AtanShifted.hi = N3.frac (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe2fb07fbae88a46
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (343640994192256002161985219924728156462029160073327462508404641116036212516483902405389294045879847512636253390398482604936257841572651863468064489232008623 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F01AtanShifted.hi) = N3.frac (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (343640994175090576936208902606621624134597134406070092877342325870283330633687595029169589230841786554682748953710371286279504739533959803261068831967017553 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F01AtanShifted.lo) = N3.frac (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082F01AtanPositive.lo = N3.frac (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae3ba92cf05eb765
  have hBridge46 : q11EdgeS001G000082F01AtanPositive.hi = N3.frac (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e5da9af746d1cd0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F01AtanShifted.hi) = q11EdgeS001G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F01AtanShifted.lo) = q11EdgeS001G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082F01AtanValue_exact : atanI q11EdgeS001G000082F01AtanArgument = q11EdgeS001G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082F01AtanArgument q11EdgeS001G000082F01AtanMagnitude q11EdgeS001G000082F01AtanPositive q11EdgeS001G000082F01AtanValue
    q11EdgeS001G000082F01AtanMagnitude_exact q11EdgeS001G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01AtanArgument = N3.frac (4884629103849593088941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (4884629103849593088941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884629103849593088941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F01AtanPositive.lo = N3.frac (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae3ba92cf05eb765
  have hBridge10 : q11EdgeS001G000082F01AtanPositive.hi = N3.frac (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e5da9af746d1cd0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707089456447 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105611671335156642383485569945619594983245547165898854201423174387947497404061055266457115549353463557347469905482727486140352884383560334768879135059025742201263275114496 rfl
  have hInt13 : (558908775677436448444431583857402455680992981753531237251052031269548678299711879976913954143714446304136468579995221676638739355981529812958236000888731382001127190726221 : Int) * 1099511627776 < ((1707089456447 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254373387094242064976729590927425336197415197375140827054130682242644169732287981170840006786633725795342204622168501514372809520668704142983033768416174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G000082F01AtanPositive.lo) = N3.frac (1707089456447) 1099511627776 := root129_rdn_cert (1707089456447 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707089456449 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105611673315669277030021127420664156289562762810246102176194025083567328055932956007170457308615825255760666404562768318520895395609333099725183567349567210190240871350271 rfl
  have hInt17 : (558908775677763852949591805729255765828653585635351169427079051637413653048053482637451474109932043173905990699027759844293315374151224634035916933940317759893731970087347 : Int) * 1099511627776 ≤ (1707089456449 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254373385113729430330194033452380774891097981730793579079359831547024339080416080430126665027371364096929008123088460681992267009442931378026729336125632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G000082F01AtanPositive.hi) = N3.frac (1707089456449) 1099511627776 := root129_rup_cert (1707089456449 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082F01AtanValue.lo = N3.frac (1707089456447) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G000082F01AtanValue.hi = N3.frac (1707089456449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707089456447 : Int) * 1099511627776 = (1707089456447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082F01AtanPositive.lo) = q11EdgeS001G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707089456449 : Int) * 1099511627776 = (1707089456449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082F01AtanPositive.hi) = q11EdgeS001G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082F01 : EV := ⟨⟨((1675857198165 : Rat) / 1099511627776), ((418964299543 : Rat) / 274877906944)⟩, ⟨((1497700313067 : Rat) / 1099511627776), ((2995400626137 : Rat) / 2199023255552)⟩, ⟨((1707089456447 : Rat) / 1099511627776), ((1707089456449 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G000082F01AtU_exact : edge q11EdgeS001G000082F01U q11EdgeS001G000082Y = q11EdgeS001G000082F01 := by
  refine q11Edge082_exact q11EdgeS001G000082F01U q11EdgeS001G000082Y q11EdgeS001G000082F01LogArgument q11EdgeS001G000082F01AtanArgument q11EdgeS001G000082F01LogValue q11EdgeS001G000082F01AtanValue q11EdgeS001G000082F01
    q11EdgeS001G000082F01LogArgument_exact q11EdgeS001G000082F01AtanArgument_exact q11EdgeS001G000082F01LogValue_exact q11EdgeS001G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F01U = N3.frac (4884629103849593088941) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (4884629103849593088941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884629103849593088941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082F01LogValue.lo = N3.frac (1497700313067) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G000082F01LogValue.hi = N3.frac (2995400626137) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497700313067 : Int) * (1099511627776 : Int) = (1497700313067 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) = N3.frac (1497700313067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995400626137 : Int) * (2199023255552 : Int) = (2995400626137 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) = N3.frac (2995400626137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082F01AtanValue.lo = N3.frac (1707089456447) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G000082F01AtanValue.hi = N3.frac (1707089456449) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497700313067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398188685291 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (398188685291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4884629103849593088941 : Int) * (398188685291 : Int) * (1375716559927795410502858833920000 : Int) = (1945004040996024979090736421466831 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (1945004040996024979090736421466831) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (1707089456447 : Int) * (4299114249774360657821433856 : Int) = (474500269673833722401484375 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.lo) = N3.frac (474500269673833722401484375) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1945004040996024979090736421466831 : Int) * 4299114249774360657821433856 + (474500269673833722401484375 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (2096844127291651770259211421466831 : Int) * 1375716559927795410502858833920000 * 4299114249774360657821433856 := rfl
  have hBridge57 : ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.lo)) = N3.frac (2096844127291651770259211421466831) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995400626137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796377370585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (796377370585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4884629103849593088941 : Int) * (796377370585 : Int) * (550286623971118164201143533568000 : Int) = (778001616401340769098604324440097 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (778001616401340769098604324440097) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (1707089456449 : Int) * (4299114249774360657821433856 : Int) = (474500269674389639688515625 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.hi) = N3.frac (474500269674389639688515625) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((778001616401340769098604324440097 : Int) * 4299114249774360657821433856 + (474500269674389639688515625 : Int) * 550286623971118164201143533568000) * (550286623971118164201143533568000 : Int) = (838737650919662642978734324440097 : Int) * 550286623971118164201143533568000 * 4299114249774360657821433856 := rfl
  have hBridge77 : ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.hi)) = N3.frac (838737650919662642978734324440097) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1675857198165 : Int) * 1375716559927795410502858833920000 ≤ (2096844127291651770259211421466831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202652862790516339435878645497856 rfl
  have hInt80 : (2096844127291651770259211421466831 : Int) * 1099511627776 < ((1675857198165 : Int)+1) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173063697137279071066980188422143 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.lo))) = N3.frac (1675857198165) 1099511627776 := root129_rdn_cert (1675857198165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550286623971118164201143533568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1675857198172 : Int)-1) * 550286623971118164201143533568000 < (838737650919662642978734324440097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480003702232997777891785569206271 rfl
  have hInt84 : (838737650919662642978734324440097 : Int) * 1099511627776 ≤ (1675857198172 : Int) * 550286623971118164201143533568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70282921738120386309357964361728 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.hi))) = N3.frac (1675857198172) 1099511627776 := root129_rup_cert (1675857198172 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082F01.g.lo = N3.frac (1675857198165) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1675857198165 : Int) * 1099511627776 = (1675857198165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.lo))) = q11EdgeS001G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082F01.g.hi = N3.frac (418964299543) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1675857198172 : Int) * 274877906944 = (418964299543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F01AtanValue.hi))) = q11EdgeS001G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082F01.l.lo = N3.frac (1497700313067) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497700313067 : Int) * 1099511627776 = (1497700313067 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.lo) = q11EdgeS001G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082F01.l.hi = N3.frac (2995400626137) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995400626137 : Int) * 2199023255552 = (2995400626137 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F01LogValue.hi) = q11EdgeS001G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082F01.a.lo = N3.frac (1707089456447) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707089456447 : Int) * 1099511627776 = (1707089456447 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G000082F01AtanValue.lo = q11EdgeS001G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082F01.a.hi = N3.frac (1707089456449) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707089456449 : Int) * 1099511627776 = (1707089456449 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G000082F01AtanValue.hi = q11EdgeS001G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082F01_exact : edge (q11EdgeS001G000082X + frequencyEdge 1) q11EdgeS001G000082Y = q11EdgeS001G000082F01 := by
  rw [q11EdgeS001G000082F01U_exact]
  exact q11EdgeS001G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
