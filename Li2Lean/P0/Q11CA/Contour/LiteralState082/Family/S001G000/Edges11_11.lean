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
def q11EdgeS001G000082F02U : Rat := ((6135836026245202133941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082F02LogArgument : Rat := ((37656395268137029591340279403421220104191481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082F02AtanArgument : Rat := ((6135836026245202133941 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082F02U_exact : q11EdgeS001G000082X + frequencyEdge 2 = q11EdgeS001G000082F02U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 2 + (5 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (6135836026245202133941 : Int) * 1251206922395609045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G000082X + frequencyEdge 2) = N3.frac (6135836026245202133941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082F02U = N3.frac (6135836026245202133941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6135836026245202133941 : Int) * 1251206922395609045000 = (6135836026245202133941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X + frequencyEdge 2) = q11EdgeS001G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082F02LogArgument_exact : q11EdgeS001G000082F02U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082F02LogArgument := by
  have hBridge1 : q11EdgeS001G000082F02U = N3.frac (6135836026245202133941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6135836026245202133941 : Int) * (6135836026245202133941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (37648483740968512850234654403421220104191481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082F02U * q11EdgeS001G000082F02U) = N3.frac (37648483740968512850234654403421220104191481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02U ^ 2) = (q11EdgeS001G000082F02U * q11EdgeS001G000082F02U) := pow_two q11EdgeS001G000082F02U
  have hBridge8 : (q11EdgeS001G000082F02U ^ 2) = N3.frac (37648483740968512850234654403421220104191481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37648483740968512850234654403421220104191481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082F02U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082F02LogArgument = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 = (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082F02U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082F02AtanArgument_exact : q11EdgeS001G000082F02U / q11EdgeS001G000082Y = q11EdgeS001G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G000082F02U = N3.frac (6135836026245202133941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6135836026245202133941 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (6135836026245202133941 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082F02U / q11EdgeS001G000082Y) = N3.frac (6135836026245202133941) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082F02AtanArgument = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6135836026245202133941 : Int) * 88946765925000000000 = (6135836026245202133941 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082F02U / q11EdgeS001G000082Y) = q11EdgeS001G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082F02LogK : Int := 5
def q11EdgeS001G000082F02LogDown : Rat := ((826476130573 : Rat) / 1099511627776)
def q11EdgeS001G000082F02LogUp : Rat := ((413238065287 : Rat) / 549755813888)
def q11EdgeS001G000082F02LogY : Rat := ((-273035497203 : Rat) / 1925987758349)
theorem q11EdgeS001G000082F02LogK_exact : logRed q11EdgeS001G000082F02LogArgument = q11EdgeS001G000082F02LogK := by
  have hBridge1 : q11EdgeS001G000082F02LogArgument = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-89028995257168515909203571063378900033079 : Int) * 37656395268137029591340279403421220104191481 + (2141469726017629237902969903625504922699258 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082F02LogArgument.num = (37656395268137029591340279403421220104191481 : Int) ∧ q11EdgeS001G000082F02LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-89028995257168515909203571063378900033079) (2141469726017629237902969903625504922699258) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37656395268137029591340279403421220104191481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37656395268137029591340279403421220104191481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37656395268137029591340279403421220104191481 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37656395268137029591340279403421220104191481 : Int) * 1 * (25048300202411066162818007943772992400000000 : Int) = (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082F02LogArgument / pow2z (4 : Int)) = N3.frac (37656395268137029591340279403421220104191481) (25048300202411066162818007943772992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25048300202411066162818007943772992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25048300202411066162818007943772992399999999 rfl
  have hInt41 : (4 : Int) * 25048300202411066162818007943772992400000000 < (37656395268137029591340279403421220104191481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12775984994766824122748806435171690712574442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37656395268137029591340279403421220104191481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G000082F02LogDown_exact : rdn (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK) = q11EdgeS001G000082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogArgument = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37656395268137029591340279403421220104191481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK) = N3.frac (37656395268137029591340279403421220104191481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50096600404822132325636015887545984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826476130573 : Int) * 50096600404822132325636015887545984800000000 ≤ (37656395268137029591340279403421220104191481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6628098193394658423354082032878304302176256 rfl
  have hInt18 : (37656395268137029591340279403421220104191481 : Int) * 1099511627776 < ((826476130573 : Int)+1) * 50096600404822132325636015887545984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43468502211427473902281933854667680497823743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK)) = N3.frac (826476130573) 1099511627776 := root129_rdn_cert (826476130573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F02LogDown = N3.frac (826476130573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826476130573 : Int) * 1099511627776 = (826476130573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK)) = q11EdgeS001G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F02LogUp_exact : rup (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK) = q11EdgeS001G000082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogArgument = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37656395268137029591340279403421220104191481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (37656395268137029591340279403421220104191481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK) = N3.frac (37656395268137029591340279403421220104191481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50096600404822132325636015887545984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826476130574 : Int)-1) * 50096600404822132325636015887545984800000000 < (37656395268137029591340279403421220104191481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6628098193394658423354082032878304302176255 rfl
  have hInt18 : (37656395268137029591340279403421220104191481 : Int) * 1099511627776 ≤ (826476130574 : Int) * 50096600404822132325636015887545984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43468502211427473902281933854667680497823744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK)) = N3.frac (826476130574) 1099511627776 := root129_rup_cert (826476130574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F02LogUp = N3.frac (413238065287) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826476130574 : Int) * 549755813888 = (413238065287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082F02LogArgument / pow2z q11EdgeS001G000082F02LogK)) = q11EdgeS001G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F02LogY_exact : logCoordinate q11EdgeS001G000082F02LogDown = q11EdgeS001G000082F02LogY := by
  have hBridge1 : q11EdgeS001G000082F02LogDown = N3.frac (826476130573) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826476130573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273035497203 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082F02LogDown - (1 : Rat)) = N3.frac (-273035497203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826476130573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925987758349 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082F02LogDown + (1 : Rat)) = N3.frac (1925987758349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273035497203 : Int) * 1099511627776 * (1925987758349 : Int) = (-273035497203 : Int) * 1099511627776 * (1925987758349 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082F02LogDown - (1 : Rat)) / (q11EdgeS001G000082F02LogDown + (1 : Rat))) = N3.frac (-273035497203) (1925987758349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082F02LogDown = ((q11EdgeS001G000082F02LogDown - (1 : Rat)) / (q11EdgeS001G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082F02LogDown = N3.frac (-273035497203) (1925987758349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt23 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273035497203 : Int) * 1925987758349 = (-273035497203 : Int) * 1925987758349 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082F02LogDown = q11EdgeS001G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082F02LogH0 : Rat := ((38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036 : Rat) / 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055)
def q11EdgeS001G000082F02LogH1 : Rat := ((10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727 : Rat) / 31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165)
def q11EdgeS001G000082F02LogH2 : Rat := ((569641250366732421689976464927905816064699889943529725726658226858858386336 : Rat) / 2807267668690049070936687870574417887757087672134953745407445992598679557055)
def q11EdgeS001G000082F02LogH3 : Rat := ((153763272387590851531447900011108134055606592207655 : Rat) / 1059509401598294441884741360617462382973358987973277)
def q11EdgeS001G000082F02LogH4 : Rat := ((41474652743008270998672692 : Rat) / 367233455685710395901374299)
def q11EdgeS001G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F02LogP1 : Rat := ((74548382732889420823209 : Rat) / 3709428845310206019205801)
def q11EdgeS001G000082F02LogP2 : Rat := ((5557461368089365551701581150254733775233057681 : Rat) / 13759862358419408336165472215811199778874792051601)
def q11EdgeS001G000082F02LogP3 : Rat := ((414299757091573276592264064311219639528207728936237287030465200518329 : Rat) / 51041230339819074017030688555898507050128866766090068098317199865430537401)
def q11EdgeS001G000082F02LogP4 : Rat := ((30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761 : Rat) / 189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201)
def q11EdgeS001G000082F02LogP5 : Rat := ((2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049 : Rat) / 702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001)
def q11EdgeS001G000082F02LogP6 : Rat := ((171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241 : Rat) / 2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801)
theorem q11EdgeS001G000082F02LogH6_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 6 0 = q11EdgeS001G000082F02LogH6 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082F02LogH5_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 5 1 = q11EdgeS001G000082F02LogH5 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3709428845310206019205801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH6)) = q11EdgeS001G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 5 0 q11EdgeS001G000082F02LogH6 q11EdgeS001G000082F02LogH5 q11EdgeS001G000082F02LogH6_exact hBridge32
theorem q11EdgeS001G000082F02LogH4_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 4 2 = q11EdgeS001G000082F02LogH4 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH4 = N3.frac (41474652743008270998672692) (367233455685710395901374299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40803717298412266211263811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (1 : Int) * (40803717298412266211263811 : Int) = (74548382732889420823209 : Int) * 3709428845310206019205801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH5) = N3.frac (74548382732889420823209) (40803717298412266211263811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40803717298412266211263811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367233455685710395901374299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40803717298412266211263811 + (74548382732889420823209 : Int) * 9) * (367233455685710395901374299 : Int) = (41474652743008270998672692 : Int) * 9 * 40803717298412266211263811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH5)) = N3.frac (41474652743008270998672692) (367233455685710395901374299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367233455685710395901374299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367233455685710395901374299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41474652743008270998672692 : Int) * 367233455685710395901374299 = (41474652743008270998672692 : Int) * 367233455685710395901374299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH5)) = q11EdgeS001G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 4 1 q11EdgeS001G000082F02LogH5 q11EdgeS001G000082F02LogH4 q11EdgeS001G000082F02LogH5_exact hBridge32
theorem q11EdgeS001G000082F02LogH3_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 3 3 = q11EdgeS001G000082F02LogH3 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH3 = N3.frac (153763272387590851531447900011108134055606592207655) (1059509401598294441884741360617462382973358987973277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH4 = N3.frac (41474652743008270998672692) (367233455685710395901374299) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367233455685710395901374299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151358485942613491697820194373923197567622712567611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (41474652743008270998672692 : Int) * (151358485942613491697820194373923197567622712567611 : Int) = (343540920711051404803957948169276641140554234292 : Int) * 3709428845310206019205801 * 367233455685710395901374299 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH4) = N3.frac (343540920711051404803957948169276641140554234292) (151358485942613491697820194373923197567622712567611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151358485942613491697820194373923197567622712567611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1059509401598294441884741360617462382973358987973277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151358485942613491697820194373923197567622712567611 + (343540920711051404803957948169276641140554234292 : Int) * 7) * (1059509401598294441884741360617462382973358987973277 : Int) = (153763272387590851531447900011108134055606592207655 : Int) * 7 * 151358485942613491697820194373923197567622712567611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH4)) = N3.frac (153763272387590851531447900011108134055606592207655) (1059509401598294441884741360617462382973358987973277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1059509401598294441884741360617462382973358987973277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1059509401598294441884741360617462382973358987973277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153763272387590851531447900011108134055606592207655 : Int) * 1059509401598294441884741360617462382973358987973277 = (153763272387590851531447900011108134055606592207655 : Int) * 1059509401598294441884741360617462382973358987973277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH4)) = q11EdgeS001G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 3 2 q11EdgeS001G000082F02LogH4 q11EdgeS001G000082F02LogH3 q11EdgeS001G000082F02LogH4_exact hBridge32
theorem q11EdgeS001G000082F02LogH2_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 2 4 = q11EdgeS001G000082F02LogH2 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH2 = N3.frac (569641250366732421689976464927905816064699889943529725726658226858858386336) (2807267668690049070936687870574417887757087672134953745407445992598679557055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH3 = N3.frac (153763272387590851531447900011108134055606592207655) (1059509401598294441884741360617462382973358987973277) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1059509401598294441884741360617462382973358987973277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (561453533738009814187337574114883577551417534426990749081489198519735911411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (153763272387590851531447900011108134055606592207655 : Int) * (561453533738009814187337574114883577551417534426990749081489198519735911411 : Int) = (1637543325744521500527778162604447702656471103307795329033805667824494985 : Int) * 3709428845310206019205801 * 1059509401598294441884741360617462382973358987973277 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH3) = N3.frac (1637543325744521500527778162604447702656471103307795329033805667824494985) (561453533738009814187337574114883577551417534426990749081489198519735911411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (561453533738009814187337574114883577551417534426990749081489198519735911411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2807267668690049070936687870574417887757087672134953745407445992598679557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 561453533738009814187337574114883577551417534426990749081489198519735911411 + (1637543325744521500527778162604447702656471103307795329033805667824494985 : Int) * 5) * (2807267668690049070936687870574417887757087672134953745407445992598679557055 : Int) = (569641250366732421689976464927905816064699889943529725726658226858858386336 : Int) * 5 * 561453533738009814187337574114883577551417534426990749081489198519735911411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH3)) = N3.frac (569641250366732421689976464927905816064699889943529725726658226858858386336) (2807267668690049070936687870574417887757087672134953745407445992598679557055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2807267668690049070936687870574417887757087672134953745407445992598679557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2807267668690049070936687870574417887757087672134953745407445992598679557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569641250366732421689976464927905816064699889943529725726658226858858386336 : Int) * 2807267668690049070936687870574417887757087672134953745407445992598679557055 = (569641250366732421689976464927905816064699889943529725726658226858858386336 : Int) * 2807267668690049070936687870574417887757087672134953745407445992598679557055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH3)) = q11EdgeS001G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 2 3 q11EdgeS001G000082F02LogH3 q11EdgeS001G000082F02LogH2 q11EdgeS001G000082F02LogH3_exact hBridge32
theorem q11EdgeS001G000082F02LogH1_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 1 5 = q11EdgeS001G000082F02LogH1 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH1 = N3.frac (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727) (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH2 = N3.frac (569641250366732421689976464927905816064699889943529725726658226858858386336) (2807267668690049070936687870574417887757087672134953745407445992598679557055) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2807267668690049070936687870574417887757087672134953745407445992598679557055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (569641250366732421689976464927905816064699889943529725726658226858858386336 : Int) * (10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055 : Int) = (42465833952780854722212566979164826557660055177989216173409010220409623475013445250180918477272224 : Int) * 3709428845310206019205801 * 2807267668690049070936687870574417887757087672134953745407445992598679557055 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH2) = N3.frac (42465833952780854722212566979164826557660055177989216173409010220409623475013445250180918477272224) (10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055 + (42465833952780854722212566979164826557660055177989216173409010220409623475013445250180918477272224 : Int) * 3) * (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 : Int) = (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727 : Int) * 3 * 10413359666745602716547490716564371766154432080866900937480424074850227427931777894248515765566476055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH2)) = N3.frac (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727) (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727 : Int) * 31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 = (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727 : Int) * 31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH2)) = q11EdgeS001G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 1 4 q11EdgeS001G000082F02LogH2 q11EdgeS001G000082F02LogH1 q11EdgeS001G000082F02LogH2_exact hBridge32
theorem q11EdgeS001G000082F02LogH0_exact : hsum (q11EdgeS001G000082F02LogY ^ 2) 0 6 = q11EdgeS001G000082F02LogH0 := by
  have hBridge1 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt2 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge6 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge8 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F02LogH0 = N3.frac (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036) (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F02LogH1 = N3.frac (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727) (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165) := rfl
  have hInt19 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74548382732889420823209 : Int) * (10540757168603945280714128417501866245827412246400868586000651105511456298356818229999058520998292727 : Int) * (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) = (261932133233178245276669304189528187635568458827164489402648088100013428553290021163196522602396775286669752564577299166981 : Int) * 3709428845310206019205801 * 31240079000236808149642472149693115298463296242600702812441272224550682283795333682745547296699428165 := rfl
  have hBridge23 : ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH1) = N3.frac (261932133233178245276669304189528187635568458827164489402648088100013428553290021163196522602396775286669752564577299166981) (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 + (261932133233178245276669304189528187635568458827164489402648088100013428553290021163196522602396775286669752564577299166981 : Int) * 1) * (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) = (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036 : Int) * 1 * 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH1)) = N3.frac (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036) (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036 : Int) * 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 = (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036 : Int) * 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F02LogY ^ 2) * q11EdgeS001G000082F02LogH1)) = q11EdgeS001G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 0 5 q11EdgeS001G000082F02LogH1 q11EdgeS001G000082F02LogH0 q11EdgeS001G000082F02LogH1_exact hBridge32
theorem q11EdgeS001G000082F02LogP0_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F02LogP0 := by
  have hBridge1 : q11EdgeS001G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082F02LogP1_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F02LogP1 := by
  have hBridge1 : q11EdgeS001G000082F02LogP1 = N3.frac (74548382732889420823209) (3709428845310206019205801) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74548382732889420823209 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP0 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74548382732889420823209 : Int) * 3709428845310206019205801 = (74548382732889420823209 : Int) * 3709428845310206019205801 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP0 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 0 q11EdgeS001G000082F02LogP0 q11EdgeS001G000082F02LogP1 q11EdgeS001G000082F02LogP0_exact hBridge19
theorem q11EdgeS001G000082F02LogP2_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F02LogP2 := by
  have hBridge1 : q11EdgeS001G000082F02LogP2 = N3.frac (5557461368089365551701581150254733775233057681) (13759862358419408336165472215811199778874792051601) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP1 = N3.frac (74548382732889420823209) (3709428845310206019205801) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13759862358419408336165472215811199778874792051601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74548382732889420823209 : Int) * (74548382732889420823209 : Int) * (13759862358419408336165472215811199778874792051601 : Int) = (5557461368089365551701581150254733775233057681 : Int) * 3709428845310206019205801 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP1 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (5557461368089365551701581150254733775233057681) (13759862358419408336165472215811199778874792051601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13759862358419408336165472215811199778874792051601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13759862358419408336165472215811199778874792051601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5557461368089365551701581150254733775233057681 : Int) * 13759862358419408336165472215811199778874792051601 = (5557461368089365551701581150254733775233057681 : Int) * 13759862358419408336165472215811199778874792051601 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP1 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 1 q11EdgeS001G000082F02LogP1 q11EdgeS001G000082F02LogP2 q11EdgeS001G000082F02LogP1_exact hBridge19
theorem q11EdgeS001G000082F02LogP3_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F02LogP3 := by
  have hBridge1 : q11EdgeS001G000082F02LogP3 = N3.frac (414299757091573276592264064311219639528207728936237287030465200518329) (51041230339819074017030688555898507050128866766090068098317199865430537401) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP2 = N3.frac (5557461368089365551701581150254733775233057681) (13759862358419408336165472215811199778874792051601) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (13759862358419408336165472215811199778874792051601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51041230339819074017030688555898507050128866766090068098317199865430537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5557461368089365551701581150254733775233057681 : Int) * (74548382732889420823209 : Int) * (51041230339819074017030688555898507050128866766090068098317199865430537401 : Int) = (414299757091573276592264064311219639528207728936237287030465200518329 : Int) * 13759862358419408336165472215811199778874792051601 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP2 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (414299757091573276592264064311219639528207728936237287030465200518329) (51041230339819074017030688555898507050128866766090068098317199865430537401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51041230339819074017030688555898507050128866766090068098317199865430537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51041230339819074017030688555898507050128866766090068098317199865430537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414299757091573276592264064311219639528207728936237287030465200518329 : Int) * 51041230339819074017030688555898507050128866766090068098317199865430537401 = (414299757091573276592264064311219639528207728936237287030465200518329 : Int) * 51041230339819074017030688555898507050128866766090068098317199865430537401 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP2 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 2 q11EdgeS001G000082F02LogP2 q11EdgeS001G000082F02LogP3 q11EdgeS001G000082F02LogP2_exact hBridge19
theorem q11EdgeS001G000082F02LogP4_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F02LogP4 := by
  have hBridge1 : q11EdgeS001G000082F02LogP4 = N3.frac (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761) (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP3 = N3.frac (414299757091573276592264064311219639528207728936237287030465200518329) (51041230339819074017030688555898507050128866766090068098317199865430537401) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (51041230339819074017030688555898507050128866766090068098317199865430537401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414299757091573276592264064311219639528207728936237287030465200518329 : Int) * (74548382732889420823209 : Int) * (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 : Int) = (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761 : Int) * 51041230339819074017030688555898507050128866766090068098317199865430537401 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP3 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761) (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761 : Int) * 189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 = (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761 : Int) * 189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP3 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 3 q11EdgeS001G000082F02LogP3 q11EdgeS001G000082F02LogP4 q11EdgeS001G000082F02LogP3_exact hBridge19
theorem q11EdgeS001G000082F02LogP5_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F02LogP5 := by
  have hBridge1 : q11EdgeS001G000082F02LogP5 = N3.frac (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049) (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP4 = N3.frac (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761) (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30885376857805722626431074015946300603584698776103115252163284009949112250802067432673097761 : Int) * (74548382732889420823209 : Int) * (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 : Int) = (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049 : Int) * 189333812122647322119045285755715850293716946924852744317825892270004135053305052622700286646663201 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP4 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049) (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049 : Int) * 702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 = (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049 : Int) * 702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP4 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 4 q11EdgeS001G000082F02LogP4 q11EdgeS001G000082F02LogP5 q11EdgeS001G000082F02LogP4_exact hBridge19
theorem q11EdgeS001G000082F02LogP6_exact : (q11EdgeS001G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F02LogP6 := by
  have hBridge1 : q11EdgeS001G000082F02LogP6 = N3.frac (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241) (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801) := rfl
  have hBridge2 : q11EdgeS001G000082F02LogP5 = N3.frac (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049) (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001) := rfl
  have hBridge3 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hInt4 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge8 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge10 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge9.trans hBridge8
  have hInt11 : (702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2302454894845226649365005728514376531988515703815845487677573114876350587598636302912093855413567498845976754735049 : Int) * (74548382732889420823209 : Int) * (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 : Int) = (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241 : Int) * 702320304080291142590018560247732622417635024457008809674643315844355127245559117086370579241679398875057437908176752429001 * 3709428845310206019205801 := rfl
  have hBridge15 : (q11EdgeS001G000082F02LogP5 * (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241) (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241 : Int) * 2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 = (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241 : Int) * 2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 := rfl
  have hBridge19 : (q11EdgeS001G000082F02LogP5 * (q11EdgeS001G000082F02LogY ^ 2)) = q11EdgeS001G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02LogY ^ 2) 5 q11EdgeS001G000082F02LogP5 q11EdgeS001G000082F02LogP6 q11EdgeS001G000082F02LogP5_exact hBridge19
def q11EdgeS001G000082F02LogPositive : QI := ⟨((218547559145 : Rat) / 68719476736), ((3496760946365 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F02LogPositive_exact : logPos q11EdgeS001G000082F02LogArgument q11EdgeS001G000082F02LogK = q11EdgeS001G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082F02LogArgument q11EdgeS001G000082F02LogK q11EdgeS001G000082F02LogDown q11EdgeS001G000082F02LogUp q11EdgeS001G000082F02LogY q11EdgeS001G000082F02LogH0 q11EdgeS001G000082F02LogP6 q11EdgeS001G000082F02LogPositive
    q11EdgeS001G000082F02LogDown_exact q11EdgeS001G000082F02LogUp_exact q11EdgeS001G000082F02LogY_exact q11EdgeS001G000082F02LogH0_exact q11EdgeS001G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02LogDown = N3.frac (826476130573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082F02LogUp = N3.frac (413238065287) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082F02LogY = N3.frac (-273035497203) (1925987758349) := rfl
  have hBridge7 : q11EdgeS001G000082F02LogH0 = N3.frac (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036) (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055) := rfl
  have hBridge8 : q11EdgeS001G000082F02LogP6 = N3.frac (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241) (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826476130573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826476130572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925987758349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925987758348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273035497203 : Int) * 1 < (0 : Int) * 1925987758349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273035497202 rfl
  have hBridge16 : q11EdgeS001G000082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082F02LogY) = N3.frac (273035497203) (1925987758349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273035497203) (1925987758349))
  have hInt18 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273035497203 : Int) * (38889548857649191087727690117814822420605494803962649021508030459539545427059041460913578380894763713414828837514298682762036 : Int) * (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) = (-10618227308348607558388486262788279687493173266113774890228426537377648360117670355317130363841513526511420392643859039469780464592585308 : Int) * 1925987758349 * 38627616724416012842451020813625294232969926345135484532105382371439531998505751439750381858292366938128159084949721383595055 := rfl
  have hBridge22 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0) = N3.frac (-10618227308348607558388486262788279687493173266113774890228426537377648360117670355317130363841513526511420392643859039469780464592585308) (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10618227308348607558388486262788279687493173266113774890228426537377648360117670355317130363841513526511420392643859039469780464592585308 : Int) * (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) = (-21236454616697215116776972525576559374986346532227549780456853074755296720235340710634260727683027053022840785287718078939560929185170616 : Int) * 1 * 74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) = N3.frac (-21236454616697215116776972525576559374986346532227549780456853074755296720235340710634260727683027053022840785287718078939560929185170616) (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5017597164767092710820353549221473130732031573749572721762076274465017318964250184969283466292858394085255628418598212652044891920975585778784903263125648503549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273035497203 : Int) * (171644288726136621488123244833784635663210967256328618420584823696904121605116841974627928851897966850329649256334801909467993570264952241 : Int) * (5017597164767092710820353549221473130732031573749572721762076274465017318964250184969283466292858394085255628418598212652044891920975585778784903263125648503549 : Int) = (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 1925987758349 * 2605207194602467146057577649072148739590198196697257278784185026044873097721210683762082841681224996830176167986248814996281017632134664183659834801 := rfl
  have hBridge32 : ((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) = N3.frac (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923) (5017597164767092710820353549221473130732031573749572721762076274465017318964250184969283466292858394085255628418598212652044891920975585778784903263125648503549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925987758349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273035497203 : Int) * (-273035497203 : Int) * (3709428845310206019205801 : Int) = (74548382732889420823209 : Int) * 1925987758349 * 1925987758349 := rfl
  have hBridge37 : (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) = N3.frac (74548382732889420823209) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082F02LogY ^ 2) = (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogY) := pow_two q11EdgeS001G000082F02LogY
  have hBridge39 : (q11EdgeS001G000082F02LogY ^ 2) = N3.frac (74548382732889420823209) (3709428845310206019205801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3709428845310206019205801 - (74548382732889420823209 : Int) * 1) * (3709428845310206019205801 : Int) = (3634880462577316598382592 : Int) * 1 * 3709428845310206019205801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2)) = N3.frac (3634880462577316598382592) (3709428845310206019205801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5017597164767092710820353549221473130732031573749572721762076274465017318964250184969283466292858394085255628418598212652044891920975585778784903263125648503549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3709428845310206019205801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4916758526411371050964786326040402799348358189156220520101918955622521134896721400093235069053911338298176473753185421851742215769392760215570065300158161092608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3634880462577316598382592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 3709428845310206019205801 * (4916758526411371050964786326040402799348358189156220520101918955622521134896721400093235069053911338298176473753185421851742215769392760215570065300158161092608 : Int) = (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 5017597164767092710820353549221473130732031573749572721762076274465017318964250184969283466292858394085255628418598212652044891920975585778784903263125648503549 * (3634880462577316598382592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))) = N3.frac (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923) (4916758526411371050964786326040402799348358189156220520101918955622521134896721400093235069053911338298176473753185421851742215769392760215570065300158161092608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4916758526411371050964786326040402799348358189156220520101918955622521134896721400093235069053911338298176473753185421851742215769392760215570065300158161092608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * (2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 : Int) = (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 1 * 4916758526411371050964786326040402799348358189156220520101918955622521134896721400093235069053911338298176473753185421851742215769392760215570065300158161092608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2)))) = N3.frac (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923) (2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G000082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G000082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413238065287 : Int) * 1099511627776 - (826476130573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826476130573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826476130573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826476130573 : Int) = (1 : Int) * 1099511627776 * (826476130573 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) / q11EdgeS001G000082F02LogDown) = N3.frac (1) (826476130573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21236454616697215116776972525576559374986346532227549780456853074755296720235340710634260727683027053022840785287718078939560929185170616 : Int) * 2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 - (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195) * (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) = (-38595986992898856073692576855578552108431407523065428123489526723845061058898735191575654369805589858957501213655191341018404578320637733343690758884905206664101 : Int) * 74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 * 2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) = N3.frac (-38595986992898856073692576855578552108431407523065428123489526723845061058898735191575654369805589858957501213655191341018404578320637733343690758884905206664101) (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38595986992898856073692576855578552108431407523065428123489526723845061058898735191575654369805589858957501213655191341018404578320637733343690758884905206664101 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) * (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Int) = (8201773512698492320898585417767107623779281322527513081296368482499107821862553235927590082974478588532891833216576805462169497434267633712620977140619907790758117654862234799 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogK : Rat) * L2.lo)) = N3.frac (8201773512698492320898585417767107623779281322527513081296368482499107821862553235927590082974478588532891833216576805462169497434267633712620977140619907790758117654862234799) (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21236454616697215116776972525576559374986346532227549780456853074755296720235340710634260727683027053022840785287718078939560929185170616 : Int) * 2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 + (46864983714395999949316343912534089090527012100314237078822441908120313414273051377451716865008070329204567669155971836784107417672098351566484081923 : Int) * 74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195) * (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) = (-38595986987743707865109016861153754278052657723107456792454960645174592449005500716005618718285901003806613477442688897411247676274385917399759940212591957652571 : Int) * 74396316945422338670552637283660922555803305810199130354685608515006325914003748233028617287369272776222813894096372950962350722211364195 * 2458379263205685525482393163020201399674179094578110260050959477811260567448360700046617534526955669149088236876592710925871107884696380107785032650079080546304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) = N3.frac (-38595986987743707865109016861153754278052657723107456792454960645174592449005500716005618718285901003806613477442688897411247676274385917399759940212591957652571) (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826476130573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38595986987743707865109016861153754278052657723107456792454960645174592449005500716005618718285901003806613477442688897411247676274385917399759940212591957652571 : Int) * 826476130573 + (1 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) * (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) = (-38595986987580108634018615805666850114018162267091910458521652716536632477711389332948331853859775846286561632092708680024117651674525535663219887723851929891931 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 * 826476130573 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) / q11EdgeS001G000082F02LogDown)) = N3.frac (-38595986987580108634018615805666850114018162267091910458521652716536632477711389332948331853859775846286561632092708680024117651674525535663219887723851929891931) (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38595986987580108634018615805666850114018162267091910458521652716536632477711389332948331853859775846286561632092708680024117651674525535663219887723851929891931 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720) * (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Int) = (8201773512799939377484851274458339647283937224928561227541910498687107717009902778831975061688355564644947791078618192448144499566438791419550859682836109216345025689735658321 : Int) * 135210859476312703901531623966111076982079850201796064302802771279619331209659838502563964398982561803199853028212599100922910933658300905928176795754349430046720 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) / q11EdgeS001G000082F02LogDown)) + ((q11EdgeS001G000082F02LogK : Rat) * L2.hi)) = N3.frac (8201773512799939377484851274458339647283937224928561227541910498687107717009902778831975061688355564644947791078618192448144499566438791419550859682836109216345025689735658321) (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496760946320 : Int) * 2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 ≤ (8201773512698492320898585417767107623779281322527513081296368482499107821862553235927590082974478588532891833216576805462169497434267633712620977140619907790758117654862234799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2188984662696691206122382760336863227660226435262317853363269257658499041044535119774043660249852055506191255317950359665225037733704790695124787416514143783299544877602177024 rfl
  have hInt115 : (8201773512698492320898585417767107623779281322527513081296368482499107821862553235927590082974478588532891833216576805462169497434267633712620977140619907790758117654862234799 : Int) * 1099511627776 < ((3496760946320 : Int)+1) * 2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389957816938789749030732015628084987482592973188687401435672760461681684237367927836505587472441069707428988292672029192099771029003890524513594460514310616700455122397822975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogK : Rat) * L2.lo))) = N3.frac (3496760946320) 1099511627776 := root129_rdn_cert (3496760946320 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496760946365 : Int)-1) * 2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 < (8201773512799939377484851274458339647283937224928561227541910498687107717009902778831975061688355564644947791078618192448144499566438791419550859682836109216345025689735658321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257733878984683035452996208381645325118806510401291844478527611550166419490679698767861725244268552998890783680682326731513759559405526519656652793815139761790815673669124095 rfl
  have hInt119 : (8201773512799939377484851274458339647283937224928561227541910498687107717009902778831975061688355564644947791078618192448144499566438791419550859682836109216345025689735658321 : Int) * 1099511627776 ≤ (3496760946365 : Int) * 2578942479635480955153114775964948215142819408451005254798942018120180725281903047610549247722293125213620243610622388857324808762708681219638381877028454400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2321208600650797919700118567583302890024012898049713410320414406570014305791223348842687522478024572214729459929940062125811049203303154699981729083213314638209184326330875904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) / q11EdgeS001G000082F02LogDown)) + ((q11EdgeS001G000082F02LogK : Rat) * L2.hi))) = N3.frac (3496760946365) 1099511627776 := root129_rup_cert (3496760946365 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082F02LogPositive.lo = N3.frac (218547559145) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G000082F02LogPositive.hi = N3.frac (3496760946365) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496760946320 : Int) * 68719476736 = (218547559145 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogK : Rat) * L2.lo))) = q11EdgeS001G000082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496760946365 : Int) * 1099511627776 = (3496760946365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082F02LogY * q11EdgeS001G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F02LogY) * q11EdgeS001G000082F02LogP6) / ((1 : Rat) - (q11EdgeS001G000082F02LogY ^ 2))))) + ((q11EdgeS001G000082F02LogUp - q11EdgeS001G000082F02LogDown) / q11EdgeS001G000082F02LogDown)) + ((q11EdgeS001G000082F02LogK : Rat) * L2.hi))) = q11EdgeS001G000082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082F02LogValue : QI := ⟨((218547559145 : Rat) / 68719476736), ((3496760946365 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F02LogValue_exact : logI q11EdgeS001G000082F02LogArgument = q11EdgeS001G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082F02LogArgument q11EdgeS001G000082F02LogK q11EdgeS001G000082F02LogPositive q11EdgeS001G000082F02LogValue q11EdgeS001G000082F02LogK_exact q11EdgeS001G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02LogArgument = N3.frac (37656395268137029591340279403421220104191481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (37656395268137029591340279403421220104191481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37656395268137029591340279403421220104191480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F02LogPositive.lo = N3.frac (218547559145) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G000082F02LogPositive.hi = N3.frac (3496760946365) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082F02LogValue.lo = N3.frac (218547559145) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G000082F02LogValue.hi = N3.frac (3496760946365) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218547559145 : Int) * 68719476736 = (218547559145 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G000082F02LogPositive.lo = q11EdgeS001G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496760946365 : Int) * 1099511627776 = (3496760946365 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082F02LogPositive.hi = q11EdgeS001G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082F02AtanMagnitude : Rat := ((6135836026245202133941 : Rat) / 88946765925000000000)
def q11EdgeS001G000082F02AtanReduced : Rat := ((88946765925000000000 : Rat) / 6135836026245202133941)
def q11EdgeS001G000082F02AtanRatio : Rat := ((88946765925000000000 : Rat) / 6135836026245202133941)
def q11EdgeS001G000082F02AtanDown : Rat := ((7969411419 : Rat) / 549755813888)
def q11EdgeS001G000082F02AtanUp : Rat := ((15938822839 : Rat) / 1099511627776)
def q11EdgeS001G000082F02AtanIndex : Nat := 0
theorem q11EdgeS001G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082F02AtanArgument = q11EdgeS001G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082F02AtanArgument = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (6135836026245202133941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135836026245202133941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082F02AtanMagnitude = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135836026245202133941 : Int) * 88946765925000000000 = (6135836026245202133941 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082F02AtanArgument = q11EdgeS001G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082F02AtanMagnitude = q11EdgeS001G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G000082F02AtanMagnitude = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (6135836026245202133941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6046889260320202133940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (6135836026245202133941 : Int) = (88946765925000000000 : Int) * 1 * (6135836026245202133941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082F02AtanMagnitude) = N3.frac (88946765925000000000) (6135836026245202133941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082F02AtanReduced = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hInt14 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 6135836026245202133941 = (88946765925000000000 : Int) * 6135836026245202133941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082F02AtanMagnitude) = q11EdgeS001G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082F02AtanIndex_exact : atIdx q11EdgeS001G000082F02AtanReduced = q11EdgeS001G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G000082F02AtanReduced = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6135836026245202133941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6135836026245202133940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 6135836026245202133941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5424261898845202133940 rfl
  have hBridge13 : q11EdgeS001G000082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082F02AtanIndex]
theorem q11EdgeS001G000082F02AtanRatio_exact : (q11EdgeS001G000082F02AtanReduced - (q11EdgeS001G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082F02AtanReduced * ((q11EdgeS001G000082F02AtanIndex : Rat) / 4)) = q11EdgeS001G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G000082F02AtanReduced = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 6135836026245202133941) * (6135836026245202133941 : Int) = (88946765925000000000 : Int) * 6135836026245202133941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082F02AtanReduced - ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (6135836026245202133941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6135836026245202133941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082F02AtanReduced * ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082F02AtanReduced * ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (6135836026245202133941 : Int) = (88946765925000000000 : Int) * 6135836026245202133941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F02AtanReduced - ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F02AtanReduced * ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (6135836026245202133941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082F02AtanRatio = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hInt35 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6135836026245202133941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 6135836026245202133941 = (88946765925000000000 : Int) * 6135836026245202133941 := rfl
  have hBridge38 : ((q11EdgeS001G000082F02AtanReduced - ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F02AtanReduced * ((q11EdgeS001G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082F02AtanDown_exact : rdn q11EdgeS001G000082F02AtanRatio = q11EdgeS001G000082F02AtanDown := by
  have hBridge1 : q11EdgeS001G000082F02AtanRatio = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hInt2 : 0 < (6135836026245202133941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15938822838 : Int) * 6135836026245202133941 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2267405172414854255442 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((15938822838 : Int)+1) * 6135836026245202133941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3868430853830347878498 rfl
  have hBridge5 : (rdn q11EdgeS001G000082F02AtanRatio) = N3.frac (15938822838) 1099511627776 := root129_rdn_cert (15938822838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15938822838 : Int) * 549755813888 = (7969411419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082F02AtanRatio) = q11EdgeS001G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082F02AtanUp_exact : rup q11EdgeS001G000082F02AtanRatio = q11EdgeS001G000082F02AtanUp := by
  have hBridge1 : q11EdgeS001G000082F02AtanRatio = N3.frac (88946765925000000000) (6135836026245202133941) := rfl
  have hInt2 : 0 < (6135836026245202133941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15938822839 : Int)-1) * 6135836026245202133941 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2267405172414854255441 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (15938822839 : Int) * 6135836026245202133941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3868430853830347878499 rfl
  have hBridge5 : (rup q11EdgeS001G000082F02AtanRatio) = N3.frac (15938822839) 1099511627776 := root129_rup_cert (15938822839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F02AtanUp = N3.frac (15938822839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15938822839 : Int) * 1099511627776 = (15938822839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082F02AtanRatio) = q11EdgeS001G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082F02AtanH0 : Rat := ((970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G000082F02AtanH1 : Rat := ((3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G000082F02AtanH2 : Rat := ((2125418850682029177325009421299645497803441424425229277341879454649793413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G000082F02AtanH3 : Rat := ((1004618178484086683505024156172626883812701219991 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G000082F02AtanH4 : Rat := ((3323974400274942642099935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F02AtanP1 : Rat := ((63511518365287593561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G000082F02AtanP2 : Rat := ((4033712965064263280687297205586328660721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G000082F02AtanP3 : Rat := ((256187235060977630632241126365543695659127566993618113217481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G000082F02AtanP4 : Rat := ((16270840284527530481967699467208383037006768950128653374553654467992881528239841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G000082F02AtanP5 : Rat := ((1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G000082F02AtanP6 : Rat := ((65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G000082F02AtanH6_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 6 0 = q11EdgeS001G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082F02AtanH5_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 5 1 = q11EdgeS001G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-63511518365287593561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH6)) = q11EdgeS001G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 5 0 q11EdgeS001G000082F02AtanH6 q11EdgeS001G000082F02AtanH5 q11EdgeS001G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad788946142f80c3 : q11EdgeS001G000082F02AtanH4 = N3.frac (3323974400274942642099935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanH4_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 4 2 = q11EdgeS001G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH4 = N3.frac (3323974400274942642099935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ad788946142f80c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63511518365287593561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-63511518365287593561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH5) = N3.frac (-63511518365287593561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-63511518365287593561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323974400274942642099935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH5)) = N3.frac (3323974400274942642099935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323974400274942642099935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323974400274942642099935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH5)) = q11EdgeS001G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 4 1 q11EdgeS001G000082F02AtanH5 q11EdgeS001G000082F02AtanH4 q11EdgeS001G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7eacbcf50b650f3 : q11EdgeS001G000082F02AtanH3 = N3.frac (1004618178484086683505024156172626883812701219991) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanH3_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 3 3 = q11EdgeS001G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH3 = N3.frac (1004618178484086683505024156172626883812701219991) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7eacbcf50b650f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH4 = N3.frac (3323974400274942642099935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ad788946142f80c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-63511518365287593561 : Int) * (3323974400274942642099935 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-23456740129867537144166617116813171536057615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH4) = N3.frac (-23456740129867537144166617116813171536057615) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-23456740129867537144166617116813171536057615 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004618178484086683505024156172626883812701219991 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH4)) = N3.frac (1004618178484086683505024156172626883812701219991) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004618178484086683505024156172626883812701219991 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004618178484086683505024156172626883812701219991 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH4)) = q11EdgeS001G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 3 2 q11EdgeS001G000082F02AtanH4 q11EdgeS001G000082F02AtanH3 q11EdgeS001G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63fe068350e72cf3 : q11EdgeS001G000082F02AtanH2 = N3.frac (2125418850682029177325009421299645497803441424425229277341879454649793413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanH2_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 2 4 = q11EdgeS001G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH2 = N3.frac (2125418850682029177325009421299645497803441424425229277341879454649793413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63fe068350e72cf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH3 = N3.frac (1004618178484086683505024156172626883812701219991) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7eacbcf50b650f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-63511518365287593561 : Int) * (1004618178484086683505024156172626883812701219991 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-63804825892893840979076856335668310300027800649956329635601256077951 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH3) = N3.frac (-63804825892893840979076856335668310300027800649956329635601256077951) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-63804825892893840979076856335668310300027800649956329635601256077951 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125418850682029177325009421299645497803441424425229277341879454649793413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH3)) = N3.frac (2125418850682029177325009421299645497803441424425229277341879454649793413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125418850682029177325009421299645497803441424425229277341879454649793413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125418850682029177325009421299645497803441424425229277341879454649793413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH3)) = q11EdgeS001G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 2 3 q11EdgeS001G000082F02AtanH3 q11EdgeS001G000082F02AtanH2 q11EdgeS001G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f9ce79fa747cadb6 : q11EdgeS001G000082F02AtanH1 = N3.frac (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanH1_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 1 5 = q11EdgeS001G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH1 = N3.frac (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f9ce79fa747cadb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH2 = N3.frac (2125418850682029177325009421299645497803441424425229277341879454649793413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63fe068350e72cf3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63511518365287593561 : Int) * (2125418850682029177325009421299645497803441424425229277341879454649793413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-134988578369020145647027349484483257115562951484335618214539819433718746720001001840559013693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH2) = N3.frac (-134988578369020145647027349484483257115562951484335618214539819433718746720001001840559013693) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-134988578369020145647027349484483257115562951484335618214539819433718746720001001840559013693 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH2)) = N3.frac (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH2)) = q11EdgeS001G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 1 4 q11EdgeS001G000082F02AtanH2 q11EdgeS001G000082F02AtanH1 q11EdgeS001G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d76ceb0e820185d8 : q11EdgeS001G000082F02AtanH0 = N3.frac (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanH0_exact : hsum (-q11EdgeS001G000082F02AtanDown ^ 2) 0 6 = q11EdgeS001G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge8 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (-63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F02AtanH0 = N3.frac (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d76ceb0e820185d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F02AtanH1 = N3.frac (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f9ce79fa747cadb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-63511518365287593561 : Int) * (3211919287505324118164947030745599535080376909220981822948524423555583978234631449177448649015881 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-67997956938738611690549567470684535472380441092161344969357141091559849363538126080391712722602699428673227120780747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH1) = N3.frac (-67997956938738611690549567470684535472380441092161344969357141091559849363538126080391712722602699428673227120780747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-67997956938738611690549567470684535472380441092161344969357141091559849363538126080391712722602699428673227120780747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH1)) = N3.frac (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F02AtanDown ^ 2)) * q11EdgeS001G000082F02AtanH1)) = q11EdgeS001G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F02AtanDown ^ 2) 0 5 q11EdgeS001G000082F02AtanH1 q11EdgeS001G000082F02AtanH0 q11EdgeS001G000082F02AtanH1_exact hBridge33
theorem q11EdgeS001G000082F02AtanP0_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c964e560dce137eb : q11EdgeS001G000082F02AtanP1 = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP1_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP1 = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c964e560dce137eb
  have hBridge2 : q11EdgeS001G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP0 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63511518365287593561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (63511518365287593561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP0 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 0 q11EdgeS001G000082F02AtanP0 q11EdgeS001G000082F02AtanP1 q11EdgeS001G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee52f9596c759098 : q11EdgeS001G000082F02AtanP2 = N3.frac (4033712965064263280687297205586328660721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP2_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP2 = N3.frac (4033712965064263280687297205586328660721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee52f9596c759098
  have hBridge2 : q11EdgeS001G000082F02AtanP1 = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c964e560dce137eb
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63511518365287593561 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4033712965064263280687297205586328660721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP1 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (4033712965064263280687297205586328660721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4033712965064263280687297205586328660721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4033712965064263280687297205586328660721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP1 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 1 q11EdgeS001G000082F02AtanP1 q11EdgeS001G000082F02AtanP2 q11EdgeS001G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee62b4ae1b81c925 : q11EdgeS001G000082F02AtanP3 = N3.frac (256187235060977630632241126365543695659127566993618113217481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP3_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP3 = N3.frac (256187235060977630632241126365543695659127566993618113217481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee62b4ae1b81c925
  have hBridge2 : q11EdgeS001G000082F02AtanP2 = N3.frac (4033712965064263280687297205586328660721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee52f9596c759098
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4033712965064263280687297205586328660721 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (256187235060977630632241126365543695659127566993618113217481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP2 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (256187235060977630632241126365543695659127566993618113217481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256187235060977630632241126365543695659127566993618113217481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (256187235060977630632241126365543695659127566993618113217481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP2 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 2 q11EdgeS001G000082F02AtanP2 q11EdgeS001G000082F02AtanP3 q11EdgeS001G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_094717bc17e8c772 : q11EdgeS001G000082F02AtanP4 = N3.frac (16270840284527530481967699467208383037006768950128653374553654467992881528239841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP4_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP4 = N3.frac (16270840284527530481967699467208383037006768950128653374553654467992881528239841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_094717bc17e8c772
  have hBridge2 : q11EdgeS001G000082F02AtanP3 = N3.frac (256187235060977630632241126365543695659127566993618113217481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee62b4ae1b81c925
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256187235060977630632241126365543695659127566993618113217481 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16270840284527530481967699467208383037006768950128653374553654467992881528239841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP3 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (16270840284527530481967699467208383037006768950128653374553654467992881528239841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16270840284527530481967699467208383037006768950128653374553654467992881528239841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16270840284527530481967699467208383037006768950128653374553654467992881528239841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP3 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 3 q11EdgeS001G000082F02AtanP3 q11EdgeS001G000082F02AtanP4 q11EdgeS001G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f05f91f27fbd8931 : q11EdgeS001G000082F02AtanP5 = N3.frac (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP5_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP5 = N3.frac (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f05f91f27fbd8931
  have hBridge2 : q11EdgeS001G000082F02AtanP4 = N3.frac (16270840284527530481967699467208383037006768950128653374553654467992881528239841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_094717bc17e8c772
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16270840284527530481967699467208383037006768950128653374553654467992881528239841 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP4 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP4 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 4 q11EdgeS001G000082F02AtanP4 q11EdgeS001G000082F02AtanP5 q11EdgeS001G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86d587ffc7e9fa86 : q11EdgeS001G000082F02AtanP6 = N3.frac (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanP6_exact : (q11EdgeS001G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G000082F02AtanP6 = N3.frac (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86d587ffc7e9fa86
  have hBridge2 : q11EdgeS001G000082F02AtanP5 = N3.frac (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f05f91f27fbd8931
  have hBridge3 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7969411419 : Int) * (7969411419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (63511518365287593561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F02AtanDown ^ 2) = (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanDown) := pow_two q11EdgeS001G000082F02AtanDown
  have hBridge10 : (q11EdgeS001G000082F02AtanDown ^ 2) = N3.frac (63511518365287593561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1033385771549431466451478371742251071513562142412072509374155380253916752144087561117537582935263801 : Int) * (63511518365287593561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F02AtanP5 * (q11EdgeS001G000082F02AtanDown ^ 2)) = N3.frac (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F02AtanP5 * (q11EdgeS001G000082F02AtanDown ^ 2)) = q11EdgeS001G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F02AtanDown ^ 2) 5 q11EdgeS001G000082F02AtanP5 q11EdgeS001G000082F02AtanP6 q11EdgeS001G000082F02AtanP5_exact hBridge19
def q11EdgeS001G000082F02AtanSeries : QI := ⟨((30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Rat) / (5005 * 2 ^ 507)), ((30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G000082F02AtanShifted : QI := ⟨((30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Rat) / (5005 * 2 ^ 507)), ((30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G000082F02AtanPositive : QI := ⟨((62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G000082F02AtanValue : QI := ⟨((1711171119671 : Rat) / 1099511627776), ((1711171119673 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8cbefe2788430ac : q11EdgeS001G000082F02AtanSeries.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_120184b79eb3c428 : q11EdgeS001G000082F02AtanSeries.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanSeries_exact : atser q11EdgeS001G000082F02AtanRatio = q11EdgeS001G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082F02AtanRatio q11EdgeS001G000082F02AtanDown q11EdgeS001G000082F02AtanUp q11EdgeS001G000082F02AtanH0 q11EdgeS001G000082F02AtanP6 q11EdgeS001G000082F02AtanSeries
    q11EdgeS001G000082F02AtanDown_exact q11EdgeS001G000082F02AtanUp_exact q11EdgeS001G000082F02AtanH0_exact q11EdgeS001G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02AtanDown = N3.frac (7969411419) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G000082F02AtanUp = N3.frac (15938822839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082F02AtanH0 = N3.frac (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d76ceb0e820185d8
  have hBridge7 : q11EdgeS001G000082F02AtanP6 = N3.frac (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86d587ffc7e9fa86
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7969411419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7969411419 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7969411419 : Int) * (970797434722221229178864998500067959621692395183176444553276592339523024600327731339167128807641718690046640454039165493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (7736684161811176956862262712505859469685146294278266953914702828856002717263269733276722678269063767389243418077007070153144964567 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) = N3.frac (7736684161811176956862262712505859469685146294278266953914702828856002717263269733276722678269063767389243418077007070153144964567) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7969411419 : Int) * (65631899408188606180768583471270508673518366114185739573159381151721311394154903267031220648968315276358890714003985361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) = N3.frac (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat)) = N3.frac (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7736684161811176956862262712505859469685146294278266953914702828856002717263269733276722678269063767389243418077007070153144964567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) - ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat))) = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7736684161811176956862262712505859469685146294278266953914702828856002717263269733276722678269063767389243418077007070153144964567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (523047608594277620202711127312397850260675809816614490841296558057501190530232895951119016069396682332606684398356424147462237259 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (30397501034605566638611403700784140377074680405763205471752561868134051889647993126914501742310665952164824914783396423118952179400966632686807545468558539 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) + ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat))) = N3.frac (30397501034605566638611403700784140377074680405763205471752561868134051889647993126914501742310665952164824914783396423118952179400966632686807545468558539) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15938822839 : Int) * 549755813888 - (7969411419 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G000082F02AtanUp - q11EdgeS001G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((30397501034605566638611403700784140377074680405763205471752561868134051889647993126914501742310665952164824914783396423118952179400966632686807545468558539 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) + ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F02AtanUp - q11EdgeS001G000082F02AtanDown)) = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082F02AtanSeries.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8cbefe2788430ac
  have hBridge52 : q11EdgeS001G000082F02AtanSeries.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120184b79eb3c428
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) - ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat))) = q11EdgeS001G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanH0) + ((q11EdgeS001G000082F02AtanDown * q11EdgeS001G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F02AtanUp - q11EdgeS001G000082F02AtanDown)) = q11EdgeS001G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ccf8d324878bf015 : q11EdgeS001G000082F02AtanShifted.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3e7c533dd3cd1c : q11EdgeS001G000082F02AtanShifted.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanShifted_exact : atanS q11EdgeS001G000082F02AtanReduced = q11EdgeS001G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082F02AtanReduced q11EdgeS001G000082F02AtanRatio q11EdgeS001G000082F02AtanIndex q11EdgeS001G000082F02AtanSeries q11EdgeS001G000082F02AtanShifted
    q11EdgeS001G000082F02AtanIndex_exact q11EdgeS001G000082F02AtanRatio_exact q11EdgeS001G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02AtanSeries.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8cbefe2788430ac
  have hBridge5 : q11EdgeS001G000082F02AtanSeries.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120184b79eb3c428
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082F02AtanSeries.lo) = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082F02AtanSeries.hi) = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082F02AtanShifted.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccf8d324878bf015
  have hBridge17 : q11EdgeS001G000082F02AtanShifted.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3e7c533dd3cd1c
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082F02AtanSeries.lo) = q11EdgeS001G000082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082F02AtanSeries.hi) = q11EdgeS001G000082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e29ce117743f1001 : q11EdgeS001G000082F02AtanPositive.lo = N3.frac (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ec5f879c6d28c2c : q11EdgeS001G000082F02AtanPositive.hi = N3.frac (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F02AtanPositive_exact : atanP q11EdgeS001G000082F02AtanMagnitude = q11EdgeS001G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082F02AtanMagnitude q11EdgeS001G000082F02AtanReduced q11EdgeS001G000082F02AtanShifted q11EdgeS001G000082F02AtanPositive
    q11EdgeS001G000082F02AtanReduced_exact q11EdgeS001G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02AtanMagnitude = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (6135836026245202133941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6046889260320202133940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082F02AtanShifted.lo = N3.frac (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccf8d324878bf015
  have hBridge24 : q11EdgeS001G000082F02AtanShifted.hi = N3.frac (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de3e7c533dd3cd1c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (30397501036512836108134296903672921399427560942905751089921285087134305867055828277401919580287000430415896364448305333063122119292533663726216464897023179 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F02AtanShifted.hi) = N3.frac (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (30397501034605566638611000954125522783307124318195174925407861147760493096490045328564797466393957672834942553141022987673556072253979898240213999545869109 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F02AtanShifted.lo) = N3.frac (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082F02AtanPositive.lo = N3.frac (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e29ce117743f1001
  have hBridge46 : q11EdgeS001G000082F02AtanPositive.hi = N3.frac (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ec5f879c6d28c2c
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F02AtanShifted.hi) = q11EdgeS001G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F02AtanShifted.lo) = q11EdgeS001G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082F02AtanValue_exact : atanI q11EdgeS001G000082F02AtanArgument = q11EdgeS001G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082F02AtanArgument q11EdgeS001G000082F02AtanMagnitude q11EdgeS001G000082F02AtanPositive q11EdgeS001G000082F02AtanValue
    q11EdgeS001G000082F02AtanMagnitude_exact q11EdgeS001G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02AtanArgument = N3.frac (6135836026245202133941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (6135836026245202133941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135836026245202133941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F02AtanPositive.lo = N3.frac (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e29ce117743f1001
  have hBridge10 : q11EdgeS001G000082F02AtanPositive.hi = N3.frac (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ec5f879c6d28c2c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711171119671 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1375256360422160784970740885974639915812457125436263713766091244071881799764439587583939482586320436724349443199929370502781439979020775218552347408051749133473697234944 rfl
  have hInt13 : (62249458955342654218445229364044727181911099652919163670618417130272634727802097873353742677547185274821818182197607279560354649681142762814748297688280571604115586295969 : Int) * 1099511627776 < ((1711171119671 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38623083465066584477275388099919241326483181156901478647962115048216081215385453349893518554745589491352281059872429407332014382804564166753882419644748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G000082F02AtanPositive.lo) = N3.frac (1711171119671) 1099511627776 := root129_rdn_cert (1711171119671 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711171119673 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1375256580323805643880563316323064153542348624289633299284945819683100736442549054650424158308365391222329097144518185949871525805537775014075717046023023354471207927807 rfl
  have hInt17 : (62249458955379032496796223869827051405508562991038455772838833613985001936363778893310763587629744789664481843602133390048774874321721112594692282321133777495313209349983 : Int) * 1099511627776 ≤ (1711171119673 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38623083245164939618365565669570817088753289658048109062443260472604862278707343882827033879023544536854301405927840591884924296978047166958359050006776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G000082F02AtanPositive.hi) = N3.frac (1711171119673) 1099511627776 := root129_rup_cert (1711171119673 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082F02AtanValue.lo = N3.frac (1711171119671) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G000082F02AtanValue.hi = N3.frac (1711171119673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711171119671 : Int) * 1099511627776 = (1711171119671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082F02AtanPositive.lo) = q11EdgeS001G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711171119673 : Int) * 1099511627776 = (1711171119673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082F02AtanPositive.hi) = q11EdgeS001G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082F02 : EV := ⟨⟨((3303654975741 : Rat) / 1099511627776), ((825913743963 : Rat) / 274877906944)⟩, ⟨((218547559145 : Rat) / 137438953472), ((3496760946365 : Rat) / 2199023255552)⟩, ⟨((1711171119671 : Rat) / 1099511627776), ((1711171119673 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G000082F02AtU_exact : edge q11EdgeS001G000082F02U q11EdgeS001G000082Y = q11EdgeS001G000082F02 := by
  refine q11Edge082_exact q11EdgeS001G000082F02U q11EdgeS001G000082Y q11EdgeS001G000082F02LogArgument q11EdgeS001G000082F02AtanArgument q11EdgeS001G000082F02LogValue q11EdgeS001G000082F02AtanValue q11EdgeS001G000082F02
    q11EdgeS001G000082F02LogArgument_exact q11EdgeS001G000082F02AtanArgument_exact q11EdgeS001G000082F02LogValue_exact q11EdgeS001G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F02U = N3.frac (6135836026245202133941) (1251206922395609045000) := rfl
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
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (6135836026245202133941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6135836026245202133941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082F02LogValue.lo = N3.frac (218547559145) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G000082F02LogValue.hi = N3.frac (3496760946365) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218547559145 : Int) * (137438953472 : Int) = (218547559145 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) = N3.frac (218547559145) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496760946365 : Int) * (2199023255552 : Int) = (3496760946365 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) = N3.frac (3496760946365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082F02AtanValue.lo = N3.frac (1711171119671) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G000082F02AtanValue.hi = N3.frac (1711171119673) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218547559145 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81108605673 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (81108605673) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171964569990974426312857354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6135836026245202133941 : Int) * (81108605673 : Int) * (171964569990974426312857354240000 : Int) = (497669104726909378689998698447293 : Int) * 1251206922395609045000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (497669104726909378689998698447293) (171964569990974426312857354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (1711171119671 : Int) * (4299114249774360657821433856 : Int) = (475634803246864375033359375 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.lo) = N3.frac (475634803246864375033359375) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171964569990974426312857354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171964569990974426312857354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((497669104726909378689998698447293 : Int) * 4299114249774360657821433856 + (475634803246864375033359375 : Int) * 171964569990974426312857354240000) * (171964569990974426312857354240000 : Int) = (516694496856783953691333073447293 : Int) * 171964569990974426312857354240000 * 4299114249774360657821433856 := rfl
  have hBridge57 : ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.lo)) = N3.frac (516694496856783953691333073447293) (171964569990974426312857354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496760946365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297737690813 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297737690813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6135836026245202133941 : Int) * (1297737690813 : Int) * (2751433119855590821005717667840000 : Int) = (7962705675906662680221013271184033 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (7962705675906662680221013271184033) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (1711171119673 : Int) * (4299114249774360657821433856 : Int) = (475634803247420292320390625 : Int) * 250241384479121809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.hi) = N3.frac (475634803247420292320390625) (4299114249774360657821433856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299114249774360657821433856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7962705675906662680221013271184033 : Int) * 4299114249774360657821433856 + (475634803247420292320390625 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (8267111949985011667306063271184033 : Int) * 2751433119855590821005717667840000 * 4299114249774360657821433856 := rfl
  have hBridge77 : ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.hi)) = N3.frac (8267111949985011667306063271184033) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171964569990974426312857354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3303654975741 : Int) * 171964569990974426312857354240000 ≤ (516694496856783953691333073447293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59725521960476751277446678970368 rfl
  have hInt80 : (516694496856783953691333073447293 : Int) * 1099511627776 < ((3303654975741 : Int)+1) * 171964569990974426312857354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112239048030497675035410675269631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.lo))) = N3.frac (3303654975741) 1099511627776 := root129_rdn_cert (3303654975741 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3303654975852 : Int)-1) * 2751433119855590821005717667840000 < (8267111949985011667306063271184033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2278194745059922613124199358660607 rfl
  have hInt84 : (8267111949985011667306063271184033 : Int) * 1099511627776 ≤ (3303654975852 : Int) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473238374795668207881518309179392 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.hi))) = N3.frac (3303654975852) 1099511627776 := root129_rup_cert (3303654975852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082F02.g.lo = N3.frac (3303654975741) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3303654975741 : Int) * 1099511627776 = (3303654975741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.lo))) = q11EdgeS001G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082F02.g.hi = N3.frac (825913743963) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3303654975852 : Int) * 274877906944 = (825913743963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F02AtanValue.hi))) = q11EdgeS001G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082F02.l.lo = N3.frac (218547559145) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218547559145 : Int) * 137438953472 = (218547559145 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.lo) = q11EdgeS001G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082F02.l.hi = N3.frac (3496760946365) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496760946365 : Int) * 2199023255552 = (3496760946365 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F02LogValue.hi) = q11EdgeS001G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082F02.a.lo = N3.frac (1711171119671) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711171119671 : Int) * 1099511627776 = (1711171119671 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G000082F02AtanValue.lo = q11EdgeS001G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082F02.a.hi = N3.frac (1711171119673) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711171119673 : Int) * 1099511627776 = (1711171119673 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G000082F02AtanValue.hi = q11EdgeS001G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082F02_exact : edge (q11EdgeS001G000082X + frequencyEdge 2) q11EdgeS001G000082Y = q11EdgeS001G000082F02 := by
  rw [q11EdgeS001G000082F02U_exact]
  exact q11EdgeS001G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
