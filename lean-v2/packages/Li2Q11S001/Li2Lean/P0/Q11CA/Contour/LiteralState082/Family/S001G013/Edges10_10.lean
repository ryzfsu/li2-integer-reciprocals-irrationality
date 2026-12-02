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
def q11EdgeS001G013082F01U : Rat := ((305365260210742254109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082F01LogArgument : Rat := ((93301896451686723618350566846942327383881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082F01AtanArgument : Rat := ((305365260210742254109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082F01U_exact : q11EdgeS001G013082X + frequencyEdge 1 = q11EdgeS001G013082F01U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 2 + (3 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (305365260210742254109 : Int) * 78256693740363205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G013082X + frequencyEdge 1) = N3.frac (305365260210742254109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082F01U = N3.frac (305365260210742254109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305365260210742254109 : Int) * 78256693740363205000 = (305365260210742254109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X + frequencyEdge 1) = q11EdgeS001G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082F01LogArgument_exact : q11EdgeS001G013082F01U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082F01LogArgument := by
  have hBridge1 : q11EdgeS001G013082F01U = N3.frac (305365260210742254109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305365260210742254109 : Int) * (305365260210742254109 : Int) * (6124110115173001632499805317872025000000 : Int) = (93247942143574326482374004346942327383881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082F01U * q11EdgeS001G013082F01U) = N3.frac (93247942143574326482374004346942327383881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01U ^ 2) = (q11EdgeS001G013082F01U * q11EdgeS001G013082F01U) := pow_two q11EdgeS001G013082F01U
  have hBridge8 : (q11EdgeS001G013082F01U ^ 2) = N3.frac (93247942143574326482374004346942327383881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93247942143574326482374004346942327383881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082F01U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082F01LogArgument = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 = (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082F01U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082F01AtanArgument_exact : q11EdgeS001G013082F01U / q11EdgeS001G013082Y = q11EdgeS001G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G013082F01U = N3.frac (305365260210742254109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305365260210742254109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (305365260210742254109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082F01U / q11EdgeS001G013082Y) = N3.frac (305365260210742254109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082F01AtanArgument = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305365260210742254109 : Int) * 7345359631250000000 = (305365260210742254109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082F01U / q11EdgeS001G013082Y) = q11EdgeS001G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082F01LogK : Int := 4
def q11EdgeS001G013082F01LogDown : Rat := ((523476666981 : Rat) / 549755813888)
def q11EdgeS001G013082F01LogUp : Rat := ((1046953333963 : Rat) / 1099511627776)
def q11EdgeS001G013082F01LogY : Rat := ((-26279146907 : Rat) / 1073232480869)
theorem q11EdgeS001G013082F01LogK_exact : logRed q11EdgeS001G013082F01LogArgument = q11EdgeS001G013082F01LogK := by
  have hBridge1 : q11EdgeS001G013082F01LogArgument = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-743550014136041733225849159144099041479 : Int) * 93301896451686723618350566846942327383881 + (11328115452021290592068152065663021431751 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082F01LogArgument.num = (93301896451686723618350566846942327383881 : Int) ∧ q11EdgeS001G013082F01LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-743550014136041733225849159144099041479) (11328115452021290592068152065663021431751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93301896451686723618350566846942327383881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93301896451686723618350566846942327383881 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93301896451686723618350566846942327383881 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97985761842768026119996885085952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93301896451686723618350566846942327383881 : Int) * 1 * (97985761842768026119996885085952400000000 : Int) = (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082F01LogArgument / pow2z (4 : Int)) = N3.frac (93301896451686723618350566846942327383881) (97985761842768026119996885085952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97985761842768026119996885085952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97985761842768026119996885085952399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93301896451686723618350566846942327383881 : Int) * 3 ≤ (4 : Int) * 97985761842768026119996885085952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112037358016011933624935839802982617848357 rfl
  have hBridge42 : (q11EdgeS001G013082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97985761842768026119996885085952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97985761842768026119996885085952399999999 rfl
  have hInt45 : (2 : Int) * 97985761842768026119996885085952400000000 ≤ (93301896451686723618350566846942327383881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83934165669524118615057930368922182151643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93301896451686723618350566846942327383881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G013082F01LogDown_exact : rdn (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK) = q11EdgeS001G013082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogArgument = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97985761842768026119996885085952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93301896451686723618350566846942327383881 : Int) * 1 * (97985761842768026119996885085952400000000 : Int) = (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK) = N3.frac (93301896451686723618350566846942327383881) (97985761842768026119996885085952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97985761842768026119996885085952400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046953333962 : Int) * 97985761842768026119996885085952400000000 ≤ (93301896451686723618350566846942327383881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89358241516218420300998118209489134278656 rfl
  have hInt18 : (93301896451686723618350566846942327383881 : Int) * 1099511627776 < ((1046953333962 : Int)+1) * 97985761842768026119996885085952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8627520326549605818998766876463265721343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK)) = N3.frac (1046953333962) 1099511627776 := root129_rdn_cert (1046953333962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F01LogDown = N3.frac (523476666981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046953333962 : Int) * 549755813888 = (523476666981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK)) = q11EdgeS001G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F01LogUp_exact : rup (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK) = q11EdgeS001G013082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogArgument = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97985761842768026119996885085952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93301896451686723618350566846942327383881 : Int) * 1 * (97985761842768026119996885085952400000000 : Int) = (93301896451686723618350566846942327383881 : Int) * 6124110115173001632499805317872025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK) = N3.frac (93301896451686723618350566846942327383881) (97985761842768026119996885085952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97985761842768026119996885085952400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046953333963 : Int)-1) * 97985761842768026119996885085952400000000 < (93301896451686723618350566846942327383881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89358241516218420300998118209489134278655 rfl
  have hInt18 : (93301896451686723618350566846942327383881 : Int) * 1099511627776 ≤ (1046953333963 : Int) * 97985761842768026119996885085952400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8627520326549605818998766876463265721344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK)) = N3.frac (1046953333963) 1099511627776 := root129_rup_cert (1046953333963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F01LogUp = N3.frac (1046953333963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046953333963 : Int) * 1099511627776 = (1046953333963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082F01LogArgument / pow2z q11EdgeS001G013082F01LogK)) = q11EdgeS001G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F01LogY_exact : logCoordinate q11EdgeS001G013082F01LogDown = q11EdgeS001G013082F01LogY := by
  have hBridge1 : q11EdgeS001G013082F01LogDown = N3.frac (523476666981) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523476666981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26279146907 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082F01LogDown - (1 : Rat)) = N3.frac (-26279146907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523476666981 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073232480869 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082F01LogDown + (1 : Rat)) = N3.frac (1073232480869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26279146907 : Int) * 549755813888 * (1073232480869 : Int) = (-26279146907 : Int) * 549755813888 * (1073232480869 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082F01LogDown - (1 : Rat)) / (q11EdgeS001G013082F01LogDown + (1 : Rat))) = N3.frac (-26279146907) (1073232480869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082F01LogDown = ((q11EdgeS001G013082F01LogDown - (1 : Rat)) / (q11EdgeS001G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082F01LogDown = N3.frac (-26279146907) (1073232480869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt23 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26279146907 : Int) * 1073232480869 = (-26279146907 : Int) * 1073232480869 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082F01LogDown = q11EdgeS001G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082F01LogH0 : Rat := ((7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468 : Rat) / 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465)
def q11EdgeS001G013082F01LogH1 : Rat := ((2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547 : Rat) / 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065)
def q11EdgeS001G013082F01LogH2 : Rat := ((1059454035858217041798123426852845038192316606533102154237234067633386855008 : Rat) / 5295001487311701699046223241729332120618229677868740996221775800598636443665)
def q11EdgeS001G013082F01LogH3 : Rat := ((131405336145251505054564914134406473326068716778495 : Rat) / 919408397855094924886895331543512555537513073233253)
def q11EdgeS001G013082F01LogH4 : Rat := ((12676322879973950149946612 : Rat) / 114030967841230616648520939)
def q11EdgeS001G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F01LogP1 : Rat := ((690593562159687666649 : Rat) / 1151827957992228450995161)
def q11EdgeS001G013082F01LogP2 : Rat := ((476919468096406393062703178355802146889201 : Rat) / 1326707644812546789158579121996410614051245415921)
def q11EdgeS001G013082F01LogP3 : Rat := ((329357514336000807424541611979684119287574663071403261625957449 : Rat) / 1528138957377114487459227486790572040582461667494586146095750591803358281)
def q11EdgeS001G013082F01LogP4 : Rat := ((227452179049359195391820773550076972729079991512543612948932600892520564841370418401 : Rat) / 1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241)
def q11EdgeS001G013082F01LogP5 : Rat := ((157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249 : Rat) / 2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801)
def q11EdgeS001G013082F01LogP6 : Rat := ((108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601 : Rat) / 2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961)
theorem q11EdgeS001G013082F01LogH6_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 6 0 = q11EdgeS001G013082F01LogH6 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082F01LogH5_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 5 1 = q11EdgeS001G013082F01LogH5 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1151827957992228450995161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH6)) = q11EdgeS001G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 5 0 q11EdgeS001G013082F01LogH6 q11EdgeS001G013082F01LogH5 q11EdgeS001G013082F01LogH6_exact hBridge32
theorem q11EdgeS001G013082F01LogH4_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 4 2 = q11EdgeS001G013082F01LogH4 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH4 = N3.frac (12676322879973950149946612) (114030967841230616648520939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12670107537914512960946771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (1 : Int) * (12670107537914512960946771 : Int) = (690593562159687666649 : Int) * 1151827957992228450995161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH5) = N3.frac (690593562159687666649) (12670107537914512960946771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12670107537914512960946771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114030967841230616648520939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12670107537914512960946771 + (690593562159687666649 : Int) * 9) * (114030967841230616648520939 : Int) = (12676322879973950149946612 : Int) * 9 * 12670107537914512960946771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH5)) = N3.frac (12676322879973950149946612) (114030967841230616648520939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114030967841230616648520939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114030967841230616648520939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12676322879973950149946612 : Int) * 114030967841230616648520939 = (12676322879973950149946612 : Int) * 114030967841230616648520939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH5)) = q11EdgeS001G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 4 1 q11EdgeS001G013082F01LogH5 q11EdgeS001G013082F01LogH4 q11EdgeS001G013082F01LogH5_exact hBridge32
theorem q11EdgeS001G013082F01LogH3_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 3 3 = q11EdgeS001G013082F01LogH3 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH3 = N3.frac (131405336145251505054564914134406473326068716778495) (919408397855094924886895331543512555537513073233253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH4 = N3.frac (12676322879973950149946612) (114030967841230616648520939) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114030967841230616648520939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131344056836442132126699333077644650791073296176179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (12676322879973950149946612 : Int) * (131344056836442132126699333077644650791073296176179 : Int) = (8754186972767561123654436680260362142202943188 : Int) * 1151827957992228450995161 * 114030967841230616648520939 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH4) = N3.frac (8754186972767561123654436680260362142202943188) (131344056836442132126699333077644650791073296176179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131344056836442132126699333077644650791073296176179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (919408397855094924886895331543512555537513073233253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131344056836442132126699333077644650791073296176179 + (8754186972767561123654436680260362142202943188 : Int) * 7) * (919408397855094924886895331543512555537513073233253 : Int) = (131405336145251505054564914134406473326068716778495 : Int) * 7 * 131344056836442132126699333077644650791073296176179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH4)) = N3.frac (131405336145251505054564914134406473326068716778495) (919408397855094924886895331543512555537513073233253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (919408397855094924886895331543512555537513073233253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (919408397855094924886895331543512555537513073233253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131405336145251505054564914134406473326068716778495 : Int) * 919408397855094924886895331543512555537513073233253 = (131405336145251505054564914134406473326068716778495 : Int) * 919408397855094924886895331543512555537513073233253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH4)) = q11EdgeS001G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 3 2 q11EdgeS001G013082F01LogH4 q11EdgeS001G013082F01LogH3 q11EdgeS001G013082F01LogH4_exact hBridge32
theorem q11EdgeS001G013082F01LogH2_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 2 4 = q11EdgeS001G013082F01LogH2 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH2 = N3.frac (1059454035858217041798123426852845038192316606533102154237234067633386855008) (5295001487311701699046223241729332120618229677868740996221775800598636443665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH3 = N3.frac (131405336145251505054564914134406473326068716778495) (919408397855094924886895331543512555537513073233253) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (919408397855094924886895331543512555537513073233253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1059000297462340339809244648345866424123645935573748199244355160119727288733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (131405336145251505054564914134406473326068716778495 : Int) * (1059000297462340339809244648345866424123645935573748199244355160119727288733 : Int) = (90747679175340397775755701395722813734134191870790998575781502731913255 : Int) * 1151827957992228450995161 * 919408397855094924886895331543512555537513073233253 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH3) = N3.frac (90747679175340397775755701395722813734134191870790998575781502731913255) (1059000297462340339809244648345866424123645935573748199244355160119727288733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1059000297462340339809244648345866424123645935573748199244355160119727288733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5295001487311701699046223241729332120618229677868740996221775800598636443665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1059000297462340339809244648345866424123645935573748199244355160119727288733 + (90747679175340397775755701395722813734134191870790998575781502731913255 : Int) * 5) * (5295001487311701699046223241729332120618229677868740996221775800598636443665 : Int) = (1059454035858217041798123426852845038192316606533102154237234067633386855008 : Int) * 5 * 1059000297462340339809244648345866424123645935573748199244355160119727288733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH3)) = N3.frac (1059454035858217041798123426852845038192316606533102154237234067633386855008) (5295001487311701699046223241729332120618229677868740996221775800598636443665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5295001487311701699046223241729332120618229677868740996221775800598636443665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5295001487311701699046223241729332120618229677868740996221775800598636443665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1059454035858217041798123426852845038192316606533102154237234067633386855008 : Int) * 5295001487311701699046223241729332120618229677868740996221775800598636443665 = (1059454035858217041798123426852845038192316606533102154237234067633386855008 : Int) * 5295001487311701699046223241729332120618229677868740996221775800598636443665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH3)) = q11EdgeS001G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 2 3 q11EdgeS001G013082F01LogH3 q11EdgeS001G013082F01LogH2 q11EdgeS001G013082F01LogH3_exact hBridge32
theorem q11EdgeS001G013082F01LogH1_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 1 5 = q11EdgeS001G013082F01LogH1 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH1 = N3.frac (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547) (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH2 = N3.frac (1059454035858217041798123426852845038192316606533102154237234067633386855008) (5295001487311701699046223241729332120618229677868740996221775800598636443665) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5295001487311701699046223241729332120618229677868740996221775800598636443665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (1059454035858217041798123426852845038192316606533102154237234067633386855008 : Int) * (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) = (731652136567783576772533597864102338100292619973555815421689780184388754979978858941376000228192 : Int) * 1151827957992228450995161 * 5295001487311701699046223241729332120618229677868740996221775800598636443665 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH2) = N3.frac (731652136567783576772533597864102338100292619973555815421689780184388754979978858941376000228192) (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 + (731652136567783576772533597864102338100292619973555815421689780184388754979978858941376000228192 : Int) * 3) * (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) = (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547 : Int) * 3 * 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH2)) = N3.frac (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547) (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547 : Int) * 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 = (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547 : Int) * 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH2)) = q11EdgeS001G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 1 4 q11EdgeS001G013082F01LogH2 q11EdgeS001G013082F01LogH1 q11EdgeS001G013082F01LogH2_exact hBridge32
theorem q11EdgeS001G013082F01LogH0_exact : hsum (q11EdgeS001G013082F01LogY ^ 2) 0 6 = q11EdgeS001G013082F01LogH0 := by
  have hBridge1 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt2 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge6 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge8 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F01LogH0 = N3.frac (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468) (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F01LogH1 = N3.frac (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547) (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065) := rfl
  have hInt19 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (690593562159687666649 : Int) * (2033708569035251088236173728234069003500027680571694560262932018415414191857965072364199679721596547 : Int) * (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) = (1404466045084735128622711491540258278578368113500380777265407293845664212408612888068258874529376008496685288523405461003 : Int) * 1151827957992228450995161 * 6098930750696049913978203583908614703485782163855163013342530985905689409308955280515774911164105065 := rfl
  have hBridge23 : ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH1) = N3.frac (1404466045084735128622711491540258278578368113500380777265407293845664212408612888068258874529376008496685288523405461003) (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 + (1404466045084735128622711491540258278578368113500380777265407293845664212408612888068258874529376008496685288523405461003 : Int) * 1) * (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) = (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468 : Int) * 1 * 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH1)) = N3.frac (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468) (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468 : Int) * 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 = (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468 : Int) * 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F01LogY ^ 2) * q11EdgeS001G013082F01LogH1)) = q11EdgeS001G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 0 5 q11EdgeS001G013082F01LogH1 q11EdgeS001G013082F01LogH0 q11EdgeS001G013082F01LogH1_exact hBridge32
theorem q11EdgeS001G013082F01LogP0_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F01LogP0 := by
  have hBridge1 : q11EdgeS001G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082F01LogP1_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F01LogP1 := by
  have hBridge1 : q11EdgeS001G013082F01LogP1 = N3.frac (690593562159687666649) (1151827957992228450995161) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (690593562159687666649 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP0 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (690593562159687666649 : Int) * 1151827957992228450995161 = (690593562159687666649 : Int) * 1151827957992228450995161 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP0 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 0 q11EdgeS001G013082F01LogP0 q11EdgeS001G013082F01LogP1 q11EdgeS001G013082F01LogP0_exact hBridge19
theorem q11EdgeS001G013082F01LogP2_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F01LogP2 := by
  have hBridge1 : q11EdgeS001G013082F01LogP2 = N3.frac (476919468096406393062703178355802146889201) (1326707644812546789158579121996410614051245415921) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP1 = N3.frac (690593562159687666649) (1151827957992228450995161) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1326707644812546789158579121996410614051245415921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (690593562159687666649 : Int) * (690593562159687666649 : Int) * (1326707644812546789158579121996410614051245415921 : Int) = (476919468096406393062703178355802146889201 : Int) * 1151827957992228450995161 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP1 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (476919468096406393062703178355802146889201) (1326707644812546789158579121996410614051245415921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1326707644812546789158579121996410614051245415921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1326707644812546789158579121996410614051245415921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476919468096406393062703178355802146889201 : Int) * 1326707644812546789158579121996410614051245415921 = (476919468096406393062703178355802146889201 : Int) * 1326707644812546789158579121996410614051245415921 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP1 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 1 q11EdgeS001G013082F01LogP1 q11EdgeS001G013082F01LogP2 q11EdgeS001G013082F01LogP1_exact hBridge19
theorem q11EdgeS001G013082F01LogP3_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F01LogP3 := by
  have hBridge1 : q11EdgeS001G013082F01LogP3 = N3.frac (329357514336000807424541611979684119287574663071403261625957449) (1528138957377114487459227486790572040582461667494586146095750591803358281) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP2 = N3.frac (476919468096406393062703178355802146889201) (1326707644812546789158579121996410614051245415921) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (1326707644812546789158579121996410614051245415921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1528138957377114487459227486790572040582461667494586146095750591803358281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (476919468096406393062703178355802146889201 : Int) * (690593562159687666649 : Int) * (1528138957377114487459227486790572040582461667494586146095750591803358281 : Int) = (329357514336000807424541611979684119287574663071403261625957449 : Int) * 1326707644812546789158579121996410614051245415921 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP2 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (329357514336000807424541611979684119287574663071403261625957449) (1528138957377114487459227486790572040582461667494586146095750591803358281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1528138957377114487459227486790572040582461667494586146095750591803358281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1528138957377114487459227486790572040582461667494586146095750591803358281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329357514336000807424541611979684119287574663071403261625957449 : Int) * 1528138957377114487459227486790572040582461667494586146095750591803358281 = (329357514336000807424541611979684119287574663071403261625957449 : Int) * 1528138957377114487459227486790572040582461667494586146095750591803358281 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP2 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 2 q11EdgeS001G013082F01LogP2 q11EdgeS001G013082F01LogP3 q11EdgeS001G013082F01LogP2_exact hBridge19
theorem q11EdgeS001G013082F01LogP4_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F01LogP4 := by
  have hBridge1 : q11EdgeS001G013082F01LogP4 = N3.frac (227452179049359195391820773550076972729079991512543612948932600892520564841370418401) (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP3 = N3.frac (329357514336000807424541611979684119287574663071403261625957449) (1528138957377114487459227486790572040582461667494586146095750591803358281) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (1528138957377114487459227486790572040582461667494586146095750591803358281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329357514336000807424541611979684119287574663071403261625957449 : Int) * (690593562159687666649 : Int) * (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 : Int) = (227452179049359195391820773550076972729079991512543612948932600892520564841370418401 : Int) * 1528138957377114487459227486790572040582461667494586146095750591803358281 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP3 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (227452179049359195391820773550076972729079991512543612948932600892520564841370418401) (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227452179049359195391820773550076972729079991512543612948932600892520564841370418401 : Int) * 1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 = (227452179049359195391820773550076972729079991512543612948932600892520564841370418401 : Int) * 1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP3 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 3 q11EdgeS001G013082F01LogP3 q11EdgeS001G013082F01LogP4 q11EdgeS001G013082F01LogP3_exact hBridge19
theorem q11EdgeS001G013082F01LogP5_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F01LogP5 := by
  have hBridge1 : q11EdgeS001G013082F01LogP5 = N3.frac (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249) (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP4 = N3.frac (227452179049359195391820773550076972729079991512543612948932600892520564841370418401) (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227452179049359195391820773550076972729079991512543612948932600892520564841370418401 : Int) * (690593562159687666649 : Int) * (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 : Int) = (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249 : Int) * 1760153174804054809228918783234809438235434967923567969218623661156043119569684063640916280278241 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP4 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249) (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249 : Int) * 2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 = (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249 : Int) * 2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP4 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 4 q11EdgeS001G013082F01LogP4 q11EdgeS001G013082F01LogP5 q11EdgeS001G013082F01LogP4_exact hBridge19
theorem q11EdgeS001G013082F01LogP6_exact : (q11EdgeS001G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F01LogP6 := by
  have hBridge1 : q11EdgeS001G013082F01LogP6 = N3.frac (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601) (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961) := rfl
  have hBridge2 : q11EdgeS001G013082F01LogP5 = N3.frac (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249) (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801) := rfl
  have hBridge3 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hInt4 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge8 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge10 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge9.trans hBridge8
  have hInt11 : (2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157077010550680048309714226582334974598970220251029650819863502714953385063747346040742883299948543608249 : Int) * (690593562159687666649 : Int) * (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 : Int) = (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601 : Int) * 2027393637088092384380212418079710173999059744298216394798141440662453894875616528082475893091139802400839522554424591801 * 1151827957992228450995161 := rfl
  have hBridge15 : (q11EdgeS001G013082F01LogP5 * (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601) (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601 : Int) * 2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 = (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601 : Int) * 2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 := rfl
  have hBridge19 : (q11EdgeS001G013082F01LogP5 * (q11EdgeS001G013082F01LogY ^ 2)) = q11EdgeS001G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01LogY ^ 2) 5 q11EdgeS001G013082F01LogP5 q11EdgeS001G013082F01LogP6 q11EdgeS001G013082F01LogP5_exact hBridge19
def q11EdgeS001G013082F01LogPositive : QI := ⟨((2994637539025 : Rat) / 1099511627776), ((2994637539027 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F01LogPositive_exact : logPos q11EdgeS001G013082F01LogArgument q11EdgeS001G013082F01LogK = q11EdgeS001G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082F01LogArgument q11EdgeS001G013082F01LogK q11EdgeS001G013082F01LogDown q11EdgeS001G013082F01LogUp q11EdgeS001G013082F01LogY q11EdgeS001G013082F01LogH0 q11EdgeS001G013082F01LogP6 q11EdgeS001G013082F01LogPositive
    q11EdgeS001G013082F01LogDown_exact q11EdgeS001G013082F01LogUp_exact q11EdgeS001G013082F01LogY_exact q11EdgeS001G013082F01LogH0_exact q11EdgeS001G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01LogDown = N3.frac (523476666981) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082F01LogUp = N3.frac (1046953333963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082F01LogY = N3.frac (-26279146907) (1073232480869) := rfl
  have hBridge7 : q11EdgeS001G013082F01LogH0 = N3.frac (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468) (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465) := rfl
  have hBridge8 : q11EdgeS001G013082F01LogP6 = N3.frac (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601) (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523476666981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523476666980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073232480869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073232480868 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26279146907 : Int) * 1 < (0 : Int) * 1073232480869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26279146906 rfl
  have hBridge16 : q11EdgeS001G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082F01LogY) = N3.frac (26279146907) (1073232480869) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26279146907) (1073232480869))
  have hInt18 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26279146907 : Int) * (7026323418555324847006058740137736011185320382106820188752825499189248409956419882693847228435328791327405630939604616051468 : Int) * (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) = (-184645785332309831361579516751150902052323229523246501906868970404529868360160919565087318221066793056139640110640894149711857845009476 : Int) * 1073232480869 * 7024918952510240111877436028646195752906742013993319807975560091895402745744011269805778969560799415318908945651081210590465 := rfl
  have hBridge22 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0) = N3.frac (-184645785332309831361579516751150902052323229523246501906868970404529868360160919565087318221066793056139640110640894149711857845009476) (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-184645785332309831361579516751150902052323229523246501906868970404529868360160919565087318221066793056139640110640894149711857845009476 : Int) * (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) = (-369291570664619662723159033502301804104646459046493003813737940809059736720321839130174636442133586112279280221281788299423715690018952 : Int) * 1 * 7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) = N3.frac (-369291570664619662723159033502301804104646459046493003813737940809059736720321839130174636442133586112279280221281788299423715690018952) (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2506221797528136229961961935355483232775571496172263998617139051925368548085203952711665120220423177658616415161515463746837509064436235062976411482891221109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26279146907 : Int) * (108476372249588977383576078412306657708415127910897339717430288672853561424357859391957046713574378667854301603505105958587601 : Int) * (2506221797528136229961961935355483232775571496172263998617139051925368548085203952711665120220423177658616415161515463746837509064436235062976411482891221109 : Int) = (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 1073232480869 * 2335208673053614528213282280031387916463630877780896796773742568365976266554260990196655546372887920668014829462681353944643394026372669651274961 := rfl
  have hBridge32 : ((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) = N3.frac (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107) (2506221797528136229961961935355483232775571496172263998617139051925368548085203952711665120220423177658616415161515463746837509064436235062976411482891221109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073232480869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26279146907 : Int) * (-26279146907 : Int) * (1151827957992228450995161 : Int) = (690593562159687666649 : Int) * 1073232480869 * 1073232480869 := rfl
  have hBridge37 : (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) = N3.frac (690593562159687666649) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082F01LogY ^ 2) = (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogY) := pow_two q11EdgeS001G013082F01LogY
  have hBridge39 : (q11EdgeS001G013082F01LogY ^ 2) = N3.frac (690593562159687666649) (1151827957992228450995161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1151827957992228450995161 - (690593562159687666649 : Int) * 1) * (1151827957992228450995161 : Int) = (1151137364430068763328512 : Int) * 1 * 1151827957992228450995161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2)) = N3.frac (1151137364430068763328512) (1151827957992228450995161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2506221797528136229961961935355483232775571496172263998617139051925368548085203952711665120220423177658616415161515463746837509064436235062976411482891221109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1151827957992228450995161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2504719159372231275854841738795575939559116911766561039205748747777655658267428372137978477497314308915822531835894677687687513724439148440215126477088227328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1151137364430068763328512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 1151827957992228450995161 * (2504719159372231275854841738795575939559116911766561039205748747777655658267428372137978477497314308915822531835894677687687513724439148440215126477088227328 : Int) = (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 2506221797528136229961961935355483232775571496172263998617139051925368548085203952711665120220423177658616415161515463746837509064436235062976411482891221109 * (1151137364430068763328512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))) = N3.frac (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107) (2504719159372231275854841738795575939559116911766561039205748747777655658267428372137978477497314308915822531835894677687687513724439148440215126477088227328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2504719159372231275854841738795575939559116911766561039205748747777655658267428372137978477497314308915822531835894677687687513724439148440215126477088227328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * (1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 : Int) = (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 1 * 2504719159372231275854841738795575939559116911766561039205748747777655658267428372137978477497314308915822531835894677687687513724439148440215126477088227328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2)))) = N3.frac (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107) (1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G013082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046953333963 : Int) * 549755813888 - (523476666981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046953333962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523476666981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1046953333962 : Int) = (1 : Int) * 1099511627776 * (523476666981 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) / q11EdgeS001G013082F01LogDown) = N3.frac (1) (1046953333962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-369291570664619662723159033502301804104646459046493003813737940809059736720321839130174636442133586112279280221281788299423715690018952 : Int) * 1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 - (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085) * (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) = (-23616962520061709762935458291837040572961785056337714115745485934431387477677126229203299469358537991054619641204753279535524467364425447105139081809235761163 : Int) * 7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 * 1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) = N3.frac (-23616962520061709762935458291837040572961785056337714115745485934431387477677126229203299469358537991054619641204753279535524467364425447105139081809235761163) (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23616962520061709762935458291837040572961785056337714115745485934431387477677126229203299469358537991054619641204753279535524467364425447105139081809235761163 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640) * (45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000 : Int) = (125237473059483421002608495849250985581430712471615735186621981434559105114180470828979853379471367591021482303262203740102023881458309809547198426121078352315759713395733477 : Int) * 482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogK : Rat) * L2.lo)) = N3.frac (125237473059483421002608495849250985581430712471615735186621981434559105114180470828979853379471367591021482303262203740102023881458309809547198426121078352315759713395733477) (45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-369291570664619662723159033502301804104646459046493003813737940809059736720321839130174636442133586112279280221281788299423715690018952 : Int) * 1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 + (2850666522285366807030896253607957974653605116511667196629836424565336803568848355101288924819882648083790150310396345610324624907700107 : Int) * 7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085) * (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) = (-23616962520061709760740445069677308131547994941059586475262209994717403736272152182287990130610524757626627169093443640511006051625420260985189120630306678773 : Int) * 7539371195306221790397096782286799619351114049674204131106929049944692709270759646293151075294803191833597330547426976094196588306314085 * 1252359579686115637927420869397787969779558455883280519602874373888827829133714186068989238748657154457911265917947338843843756862219574220107563238544113664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) = N3.frac (-23616962520061709760740445069677308131547994941059586475262209994717403736272152182287990130610524757626627169093443640511006051625420260985189120630306678773) (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046953333962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23616962520061709760740445069677308131547994941059586475262209994717403736272152182287990130610524757626627169093443640511006051625420260985189120630306678773 : Int) * 1046953333962 + (1 : Int) * 482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640) * (53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960 : Int) = (-2624106946622352774061539385942293539502142827197051086154836249371867802323959932084206233866503759839516143500959669988655426948171241779122117560792927117 : Int) * 482158438179154520602057034718148368365130005515063000047106633947198714216479961636560856918233004466295837378409725454879846391954536074741411846839483760640 * 1046953333962 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) / q11EdgeS001G013082F01LogDown)) = N3.frac (-2624106946622352774061539385942293539502142827197051086154836249371867802323959932084206233866503759839516143500959669988655426948171241779122117560792927117) (53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2624106946622352774061539385942293539502142827197051086154836249371867802323959932084206233866503759839516143500959669988655426948171241779122117560792927117 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960) * (5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000 : Int) = (13915274784391926780389386272507932783446774327562186550609649952352177421771356022897487487726758442245850415268195827879534900554919876961922018030095377021232882814659587 : Int) * 53573159797683835622450781635349818707236667279451444449678514883022079357386662404062317435359222718477315264267747272764427376883837341637934649648831528960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) / q11EdgeS001G013082F01LogDown)) + ((q11EdgeS001G013082F01LogK : Rat) * L2.hi)) = N3.frac (13915274784391926780389386272507932783446774327562186550609649952352177421771356022897487487726758442245850415268195827879534900554919876961922018030095377021232882814659587) (5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994637539025 : Int) * 45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000 ≤ (125237473059483421002608495849250985581430712471615735186621981434559105114180470828979853379471367591021482303262203740102023881458309809547198426121078352315759713395733477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860498739989409598899796938625074096971831761687575789678764760009428051406080394750615677761243947968043072038244251594196137377589032614371205159381613826147749726257152 rfl
  have hInt115 : (125237473059483421002608495849250985581430712471615735186621981434559105114180470828979853379471367591021482303262203740102023881458309809547198426121078352315759713395733477 : Int) * 1099511627776 < ((2994637539025 : Int)+1) * 45982211893001033840375617477240406834137917090898799900732673067779418393753048099189840022872257658605178582993481202590927733607724769090787110027264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43121713153011624241475820538615332737166085329211224111053908307769990342346967704439224345111013710637135510955236950996731596230135736476415904867882386173852250273742847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogK : Rat) * L2.lo))) = N3.frac (2994637539025) 1099511627776 := root129_rdn_cert (2994637539025 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994637539027 : Int)-1) * 5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000 < (13915274784391926780389386272507932783446774327562186550609649952352177421771356022897487487726758442245850415268195827879534900554919876961922018030095377021232882814659587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574317834920438099007793983712481936337858665823583172571526665086805166385810002505749330796979322401731122616367261914615717751761531475149753592097097923419017693888511 rfl
  have hInt119 : (13915274784391926780389386272507932783446774327562186550609649952352177421771356022897487487726758442245850415268195827879534900554919876961922018030095377021232882814659587 : Int) * 1099511627776 ≤ (2994637539027 : Int) * 5109134654777892648930624164137822981570879676766533322303630340864379821528116455465537780319139739845019842554831244732325303734191641010087456669696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4534816819857454549922830180425341045233021010942950149732103675777574655142306452959788449522160417443288719938463982817709585982430109534937703077598902076580982306111488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) / q11EdgeS001G013082F01LogDown)) + ((q11EdgeS001G013082F01LogK : Rat) * L2.hi))) = N3.frac (2994637539027) 1099511627776 := root129_rup_cert (2994637539027 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082F01LogPositive.lo = N3.frac (2994637539025) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082F01LogPositive.hi = N3.frac (2994637539027) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994637539025 : Int) * 1099511627776 = (2994637539025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogK : Rat) * L2.lo))) = q11EdgeS001G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994637539027 : Int) * 1099511627776 = (2994637539027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082F01LogY * q11EdgeS001G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F01LogY) * q11EdgeS001G013082F01LogP6) / ((1 : Rat) - (q11EdgeS001G013082F01LogY ^ 2))))) + ((q11EdgeS001G013082F01LogUp - q11EdgeS001G013082F01LogDown) / q11EdgeS001G013082F01LogDown)) + ((q11EdgeS001G013082F01LogK : Rat) * L2.hi))) = q11EdgeS001G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082F01LogValue : QI := ⟨((2994637539025 : Rat) / 1099511627776), ((2994637539027 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F01LogValue_exact : logI q11EdgeS001G013082F01LogArgument = q11EdgeS001G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082F01LogArgument q11EdgeS001G013082F01LogK q11EdgeS001G013082F01LogPositive q11EdgeS001G013082F01LogValue q11EdgeS001G013082F01LogK_exact q11EdgeS001G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01LogArgument = N3.frac (93301896451686723618350566846942327383881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (93301896451686723618350566846942327383881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93301896451686723618350566846942327383880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F01LogPositive.lo = N3.frac (2994637539025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082F01LogPositive.hi = N3.frac (2994637539027) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082F01LogValue.lo = N3.frac (2994637539025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082F01LogValue.hi = N3.frac (2994637539027) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994637539025 : Int) * 1099511627776 = (2994637539025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082F01LogPositive.lo = q11EdgeS001G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994637539027 : Int) * 1099511627776 = (2994637539027 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082F01LogPositive.hi = q11EdgeS001G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082F01AtanMagnitude : Rat := ((305365260210742254109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082F01AtanReduced : Rat := ((7345359631250000000 : Rat) / 305365260210742254109)
def q11EdgeS001G013082F01AtanRatio : Rat := ((7345359631250000000 : Rat) / 305365260210742254109)
def q11EdgeS001G013082F01AtanDown : Rat := ((26448025945 : Rat) / 1099511627776)
def q11EdgeS001G013082F01AtanUp : Rat := ((13224012973 : Rat) / 549755813888)
def q11EdgeS001G013082F01AtanIndex : Nat := 0
theorem q11EdgeS001G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082F01AtanArgument = q11EdgeS001G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082F01AtanArgument = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (305365260210742254109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305365260210742254109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082F01AtanMagnitude = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305365260210742254109 : Int) * 7345359631250000000 = (305365260210742254109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082F01AtanArgument = q11EdgeS001G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082F01AtanMagnitude = q11EdgeS001G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G013082F01AtanMagnitude = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (305365260210742254109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298019900579492254108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (305365260210742254109 : Int) = (7345359631250000000 : Int) * 1 * (305365260210742254109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082F01AtanMagnitude) = N3.frac (7345359631250000000) (305365260210742254109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082F01AtanReduced = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hInt14 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 305365260210742254109 = (7345359631250000000 : Int) * 305365260210742254109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082F01AtanMagnitude) = q11EdgeS001G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082F01AtanIndex_exact : atIdx q11EdgeS001G013082F01AtanReduced = q11EdgeS001G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G013082F01AtanReduced = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305365260210742254109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305365260210742254108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 305365260210742254109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246602383160742254108 rfl
  have hBridge13 : q11EdgeS001G013082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082F01AtanIndex]
theorem q11EdgeS001G013082F01AtanRatio_exact : (q11EdgeS001G013082F01AtanReduced - (q11EdgeS001G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082F01AtanReduced * ((q11EdgeS001G013082F01AtanIndex : Rat) / 4)) = q11EdgeS001G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G013082F01AtanReduced = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 305365260210742254109) * (305365260210742254109 : Int) = (7345359631250000000 : Int) * 305365260210742254109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082F01AtanReduced - ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (305365260210742254109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305365260210742254109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082F01AtanReduced * ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082F01AtanReduced * ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (305365260210742254109 : Int) = (7345359631250000000 : Int) * 305365260210742254109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F01AtanReduced - ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F01AtanReduced * ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (305365260210742254109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082F01AtanRatio = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hInt35 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305365260210742254109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 305365260210742254109 = (7345359631250000000 : Int) * 305365260210742254109 := rfl
  have hBridge38 : ((q11EdgeS001G013082F01AtanReduced - ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F01AtanReduced * ((q11EdgeS001G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082F01AtanDown_exact : rdn q11EdgeS001G013082F01AtanRatio = q11EdgeS001G013082F01AtanDown := by
  have hBridge1 : q11EdgeS001G013082F01AtanRatio = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hInt2 : 0 < (305365260210742254109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26448025945 : Int) * 305365260210742254109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419313217385141995 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((26448025945 : Int)+1) * 305365260210742254109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304945946993357112113 rfl
  have hBridge5 : (rdn q11EdgeS001G013082F01AtanRatio) = N3.frac (26448025945) 1099511627776 := root129_rdn_cert (26448025945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26448025945 : Int) * 1099511627776 = (26448025945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082F01AtanRatio) = q11EdgeS001G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082F01AtanUp_exact : rup q11EdgeS001G013082F01AtanRatio = q11EdgeS001G013082F01AtanUp := by
  have hBridge1 : q11EdgeS001G013082F01AtanRatio = N3.frac (7345359631250000000) (305365260210742254109) := rfl
  have hInt2 : 0 < (305365260210742254109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26448025946 : Int)-1) * 305365260210742254109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419313217385141994 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (26448025946 : Int) * 305365260210742254109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304945946993357112114 rfl
  have hBridge5 : (rup q11EdgeS001G013082F01AtanRatio) = N3.frac (26448025946) 1099511627776 := root129_rup_cert (26448025946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F01AtanUp = N3.frac (13224012973) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26448025946 : Int) * 549755813888 = (13224012973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082F01AtanRatio) = q11EdgeS001G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082F01AtanH0 : Rat := ((162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS001G013082F01AtanH1 : Rat := ((44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981 : Rat) / (63 * 2 ^ 320))
def q11EdgeS001G013082F01AtanH2 : Rat := ((111265381483315137667221930089092779439507888081783292984292780748184847263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G013082F01AtanH3 : Rat := ((13147598049321482298982740226668736438501914538109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G013082F01AtanH4 : Rat := ((1208353503006675853043701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F01AtanP1 : Rat := ((699498076387393143025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082F01AtanP2 : Rat := ((489297558869663292553234087062788106150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082F01AtanP3 : Rat := ((342262701210376727113791200703704201563865928658777952818140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082F01AtanP4 : Rat := ((239412101115811615413388290018895245131236970622492580880342558982732152955187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082F01AtanP5 : Rat := ((167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082F01AtanP6 : Rat := ((117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082F01AtanH6_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 6 0 = q11EdgeS001G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082F01AtanH5_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 5 1 = q11EdgeS001G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-699498076387393143025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH6)) = q11EdgeS001G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 5 0 q11EdgeS001G013082F01AtanH6 q11EdgeS001G013082F01AtanH5 q11EdgeS001G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_af7b5f20f443ba6c : q11EdgeS001G013082F01AtanH4 = N3.frac (1208353503006675853043701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanH4_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 4 2 = q11EdgeS001G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH4 = N3.frac (1208353503006675853043701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7b5f20f443ba6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-699498076387393143025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-63590734217035740275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH5) = N3.frac (-63590734217035740275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-63590734217035740275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208353503006675853043701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH5)) = N3.frac (1208353503006675853043701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208353503006675853043701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208353503006675853043701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH5)) = q11EdgeS001G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 4 1 q11EdgeS001G013082F01AtanH5 q11EdgeS001G013082F01AtanH4 q11EdgeS001G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_34bf4f3ef583ad61 : q11EdgeS001G013082F01AtanH3 = N3.frac (13147598049321482298982740226668736438501914538109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanH3_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 3 3 = q11EdgeS001G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH3 = N3.frac (13147598049321482298982740226668736438501914538109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34bf4f3ef583ad61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH4 = N3.frac (1208353503006675853043701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7b5f20f443ba6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-699498076387393143025 : Int) * (1208353503006675853043701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-845240950949137835774752539687248343068335525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH4) = N3.frac (-845240950949137835774752539687248343068335525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-845240950949137835774752539687248343068335525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13147598049321482298982740226668736438501914538109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH4)) = N3.frac (13147598049321482298982740226668736438501914538109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13147598049321482298982740226668736438501914538109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13147598049321482298982740226668736438501914538109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH4)) = q11EdgeS001G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 3 2 q11EdgeS001G013082F01AtanH4 q11EdgeS001G013082F01AtanH3 q11EdgeS001G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9981d67829ff13c2 : q11EdgeS001G013082F01AtanH2 = N3.frac (111265381483315137667221930089092779439507888081783292984292780748184847263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanH2_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 2 4 = q11EdgeS001G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH2 = N3.frac (111265381483315137667221930089092779439507888081783292984292780748184847263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9981d67829ff13c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH3 = N3.frac (13147598049321482298982740226668736438501914538109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34bf4f3ef583ad61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-699498076387393143025 : Int) * (13147598049321482298982740226668736438501914538109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-9196719544615019305162491542217411524719484276140275473681986650039725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH3) = N3.frac (-9196719544615019305162491542217411524719484276140275473681986650039725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-9196719544615019305162491542217411524719484276140275473681986650039725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111265381483315137667221930089092779439507888081783292984292780748184847263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH3)) = N3.frac (111265381483315137667221930089092779439507888081783292984292780748184847263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111265381483315137667221930089092779439507888081783292984292780748184847263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111265381483315137667221930089092779439507888081783292984292780748184847263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH3)) = q11EdgeS001G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 2 3 q11EdgeS001G013082F01AtanH3 q11EdgeS001G013082F01AtanH2 q11EdgeS001G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_370b15745578c58e : q11EdgeS001G013082F01AtanH1 = N3.frac (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanH1_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 1 5 = q11EdgeS001G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH1 = N3.frac (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_370b15745578c58e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH2 = N3.frac (111265381483315137667221930089092779439507888081783292984292780748184847263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9981d67829ff13c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-699498076387393143025 : Int) * (111265381483315137667221930089092779439507888081783292984292780748184847263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-15565984063217682148518791227958515564169719239586960542947813294032950688735781006578627758115 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH2) = N3.frac (-15565984063217682148518791227958515564169719239586960542947813294032950688735781006578627758115) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-15565984063217682148518791227958515564169719239586960542947813294032950688735781006578627758115 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH2)) = N3.frac (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH2)) = q11EdgeS001G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 1 4 q11EdgeS001G013082F01AtanH2 q11EdgeS001G013082F01AtanH1 q11EdgeS001G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_213ff76e53c39d50 : q11EdgeS001G013082F01AtanH0 = N3.frac (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanH0_exact : hsum (-q11EdgeS001G013082F01AtanDown ^ 2) 0 6 = q11EdgeS001G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge8 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (-699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F01AtanH0 = N3.frac (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_213ff76e53c39d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F01AtanH1 = N3.frac (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_370b15745578c58e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-699498076387393143025 : Int) * (44840161770275894048146937038332635891092625250250121208344925950972581290704715769475625197909981 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-31365606903207513077795260440310349670134301623622272001096942469355742664059700686678470413961594732241791200608032525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH1) = N3.frac (-31365606903207513077795260440310349670134301623622272001096942469355742664059700686678470413961594732241791200608032525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-31365606903207513077795260440310349670134301623622272001096942469355742664059700686678470413961594732241791200608032525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH1)) = N3.frac (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F01AtanDown ^ 2)) * q11EdgeS001G013082F01AtanH1)) = q11EdgeS001G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F01AtanDown ^ 2) 0 5 q11EdgeS001G013082F01AtanH1 q11EdgeS001G013082F01AtanH0 q11EdgeS001G013082F01AtanH1_exact hBridge33
theorem q11EdgeS001G013082F01AtanP0_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28be0afdd0ea9607 : q11EdgeS001G013082F01AtanP1 = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP1_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP1 = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28be0afdd0ea9607
  have hBridge2 : q11EdgeS001G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP0 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699498076387393143025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (699498076387393143025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP0 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 0 q11EdgeS001G013082F01AtanP0 q11EdgeS001G013082F01AtanP1 q11EdgeS001G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e16ac00a555713b2 : q11EdgeS001G013082F01AtanP2 = N3.frac (489297558869663292553234087062788106150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP2_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP2 = N3.frac (489297558869663292553234087062788106150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e16ac00a555713b2
  have hBridge2 : q11EdgeS001G013082F01AtanP1 = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28be0afdd0ea9607
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699498076387393143025 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (489297558869663292553234087062788106150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP1 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (489297558869663292553234087062788106150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489297558869663292553234087062788106150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (489297558869663292553234087062788106150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP1 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 1 q11EdgeS001G013082F01AtanP1 q11EdgeS001G013082F01AtanP2 q11EdgeS001G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dd529238a117903 : q11EdgeS001G013082F01AtanP3 = N3.frac (342262701210376727113791200703704201563865928658777952818140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP3_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP3 = N3.frac (342262701210376727113791200703704201563865928658777952818140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dd529238a117903
  have hBridge2 : q11EdgeS001G013082F01AtanP2 = N3.frac (489297558869663292553234087062788106150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e16ac00a555713b2
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489297558869663292553234087062788106150625 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (342262701210376727113791200703704201563865928658777952818140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP2 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (342262701210376727113791200703704201563865928658777952818140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342262701210376727113791200703704201563865928658777952818140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (342262701210376727113791200703704201563865928658777952818140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP2 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 2 q11EdgeS001G013082F01AtanP2 q11EdgeS001G013082F01AtanP3 q11EdgeS001G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_14020f5fa22e7b58 : q11EdgeS001G013082F01AtanP4 = N3.frac (239412101115811615413388290018895245131236970622492580880342558982732152955187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP4_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP4 = N3.frac (239412101115811615413388290018895245131236970622492580880342558982732152955187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14020f5fa22e7b58
  have hBridge2 : q11EdgeS001G013082F01AtanP3 = N3.frac (342262701210376727113791200703704201563865928658777952818140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6dd529238a117903
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342262701210376727113791200703704201563865928658777952818140625 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (239412101115811615413388290018895245131236970622492580880342558982732152955187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP3 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (239412101115811615413388290018895245131236970622492580880342558982732152955187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239412101115811615413388290018895245131236970622492580880342558982732152955187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (239412101115811615413388290018895245131236970622492580880342558982732152955187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP3 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 3 q11EdgeS001G013082F01AtanP3 q11EdgeS001G013082F01AtanP4 q11EdgeS001G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e866d95f1c257e1b : q11EdgeS001G013082F01AtanP5 = N3.frac (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP5_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP5 = N3.frac (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e866d95f1c257e1b
  have hBridge2 : q11EdgeS001G013082F01AtanP4 = N3.frac (239412101115811615413388290018895245131236970622492580880342558982732152955187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14020f5fa22e7b58
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239412101115811615413388290018895245131236970622492580880342558982732152955187890625 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP4 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP4 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 4 q11EdgeS001G013082F01AtanP4 q11EdgeS001G013082F01AtanP5 q11EdgeS001G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d809574a5c55174 : q11EdgeS001G013082F01AtanP6 = N3.frac (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanP6_exact : (q11EdgeS001G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G013082F01AtanP6 = N3.frac (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d809574a5c55174
  have hBridge2 : q11EdgeS001G013082F01AtanP5 = N3.frac (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e866d95f1c257e1b
  have hBridge3 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26448025945 : Int) * (26448025945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (699498076387393143025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F01AtanDown ^ 2) = (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanDown) := pow_two q11EdgeS001G013082F01AtanDown
  have hBridge10 : (q11EdgeS001G013082F01AtanDown ^ 2) = N3.frac (699498076387393143025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167468304194374284489590424727942251949998694100119801305600997896317583578483699145721216428638681640625 : Int) * (699498076387393143025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F01AtanP5 * (q11EdgeS001G013082F01AtanDown ^ 2)) = N3.frac (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F01AtanP5 * (q11EdgeS001G013082F01AtanDown ^ 2)) = q11EdgeS001G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F01AtanDown ^ 2) 5 q11EdgeS001G013082F01AtanP5 q11EdgeS001G013082F01AtanP6 q11EdgeS001G013082F01AtanP5_exact hBridge19
def q11EdgeS001G013082F01AtanSeries : QI := ⟨((67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Rat) / (819 * 2 ^ 520)), ((67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G013082F01AtanShifted : QI := ⟨((67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Rat) / (819 * 2 ^ 520)), ((67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G013082F01AtanPositive : QI := ⟨((414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Rat) / (78105926513671875 * 2 ^ 520)), ((414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G013082F01AtanValue : QI := ⟨((106291618719 : Rat) / 68719476736), ((850332949753 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8211661bfd385698 : q11EdgeS001G013082F01AtanSeries.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_324853f67a14c265 : q11EdgeS001G013082F01AtanSeries.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanSeries_exact : atser q11EdgeS001G013082F01AtanRatio = q11EdgeS001G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082F01AtanRatio q11EdgeS001G013082F01AtanDown q11EdgeS001G013082F01AtanUp q11EdgeS001G013082F01AtanH0 q11EdgeS001G013082F01AtanP6 q11EdgeS001G013082F01AtanSeries
    q11EdgeS001G013082F01AtanDown_exact q11EdgeS001G013082F01AtanUp_exact q11EdgeS001G013082F01AtanH0_exact q11EdgeS001G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01AtanDown = N3.frac (26448025945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F01AtanUp = N3.frac (13224012973) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082F01AtanH0 = N3.frac (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_213ff76e53c39d50
  have hBridge7 : q11EdgeS001G013082F01AtanP6 = N3.frac (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d809574a5c55174
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26448025945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26448025945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (26448025945 : Int) * (162650376712572033635245112575749437733101330646617459036330442519591444444396935560980978786234721785729658043082484050163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (4301781383258128953266375403837866906984225978255762183082842241351485693465436261595318056589830530648834726679423465933759705479035 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) = N3.frac (4301781383258128953266375403837866906984225978255762183082842241351485693465436261595318056589830530648834726679423465933759705479035) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26448025945 : Int) * (117143756639823614743270588716876371208433564249152781634861119908969466309749424325836761500001798619510315440354082275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) = N3.frac (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat)) = N3.frac (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((4301781383258128953266375403837866906984225978255762183082842241351485693465436261595318056589830530648834726679423465933759705479035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) - ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat))) = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((4301781383258128953266375403837866906984225978255762183082842241351485693465436261595318056589830530648834726679423465933759705479035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3098221114904820982953705044539370525078101910070417212947726415824180483173056181018544801986824687435474005961618868006195885009765625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (67606949599257728069910708830097702686307878452626354579929669304233770704402477488824724661182582715916746483210207867460189689354798615484951592620504496455 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) + ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat))) = N3.frac (67606949599257728069910708830097702686307878452626354579929669304233770704402477488824724661182582715916746483210207867460189689354798615484951592620504496455) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13224012973 : Int) * 1099511627776 - (26448025945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082F01AtanUp - q11EdgeS001G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((67606949599257728069910708830097702686307878452626354579929669304233770704402477488824724661182582715916746483210207867460189689354798615484951592620504496455 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) + ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F01AtanUp - q11EdgeS001G013082F01AtanDown)) = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082F01AtanSeries.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8211661bfd385698
  have hBridge52 : q11EdgeS001G013082F01AtanSeries.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324853f67a14c265
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) - ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat))) = q11EdgeS001G013082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanH0) + ((q11EdgeS001G013082F01AtanDown * q11EdgeS001G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F01AtanUp - q11EdgeS001G013082F01AtanDown)) = q11EdgeS001G013082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a0565615711cb68 : q11EdgeS001G013082F01AtanShifted.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f748489f78b99304 : q11EdgeS001G013082F01AtanShifted.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanShifted_exact : atanS q11EdgeS001G013082F01AtanReduced = q11EdgeS001G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082F01AtanReduced q11EdgeS001G013082F01AtanRatio q11EdgeS001G013082F01AtanIndex q11EdgeS001G013082F01AtanSeries q11EdgeS001G013082F01AtanShifted
    q11EdgeS001G013082F01AtanIndex_exact q11EdgeS001G013082F01AtanRatio_exact q11EdgeS001G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01AtanSeries.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8211661bfd385698
  have hBridge5 : q11EdgeS001G013082F01AtanSeries.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324853f67a14c265
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082F01AtanSeries.lo) = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082F01AtanSeries.hi) = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082F01AtanShifted.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a0565615711cb68
  have hBridge17 : q11EdgeS001G013082F01AtanShifted.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f748489f78b99304
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082F01AtanSeries.lo) = q11EdgeS001G013082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082F01AtanSeries.hi) = q11EdgeS001G013082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4eb844e1fff52213 : q11EdgeS001G013082F01AtanPositive.lo = N3.frac (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0589ce662e0782e : q11EdgeS001G013082F01AtanPositive.hi = N3.frac (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F01AtanPositive_exact : atanP q11EdgeS001G013082F01AtanMagnitude = q11EdgeS001G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082F01AtanMagnitude q11EdgeS001G013082F01AtanReduced q11EdgeS001G013082F01AtanShifted q11EdgeS001G013082F01AtanPositive
    q11EdgeS001G013082F01AtanReduced_exact q11EdgeS001G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01AtanMagnitude = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (305365260210742254109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298019900579492254108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082F01AtanShifted.lo = N3.frac (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a0565615711cb68
  have hBridge24 : q11EdgeS001G013082F01AtanShifted.hi = N3.frac (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f748489f78b99304
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (67606949601814440132619506467599230817508481657034456458772280676787420254335656942918112704061113414325746407590106124048621713506170507566288698286356150599 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F01AtanShifted.hi) = N3.frac (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (67606949599257728069520332969619695242455711617014393893769828463564898135571063960430877920302777637108409838159867956843319964603634638116170911109274027705 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F01AtanShifted.lo) = N3.frac (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082F01AtanPositive.lo = N3.frac (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb844e1fff52213
  have hBridge46 : q11EdgeS001G013082F01AtanPositive.hi = N3.frac (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0589ce662e0782e
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F01AtanShifted.hi) = q11EdgeS001G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F01AtanShifted.lo) = q11EdgeS001G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082F01AtanValue_exact : atanI q11EdgeS001G013082F01AtanArgument = q11EdgeS001G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082F01AtanArgument q11EdgeS001G013082F01AtanMagnitude q11EdgeS001G013082F01AtanPositive q11EdgeS001G013082F01AtanValue
    q11EdgeS001G013082F01AtanMagnitude_exact q11EdgeS001G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01AtanArgument = N3.frac (305365260210742254109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (305365260210742254109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305365260210742254109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F01AtanPositive.lo = N3.frac (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb844e1fff52213
  have hBridge10 : q11EdgeS001G013082F01AtanPositive.hi = N3.frac (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0589ce662e0782e
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1700665899504 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106752064866774451442973683252867937118339978543580452109884578888848677788966456777227822877614262165484943238787366319218909326051860164174714989065596363646613522703450112 rfl
  have hInt13 : (414668371191063180543967650437108686323633025658135748981831146539354071073836094369015641131713536968121997386859186738482962355277670147323342357387077762289989526801624937 : Int) * 1099511627776 < ((1700665899504 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161338625919919567711106552917312433448203005027346554148796984158224680136576389267711997683877288305172676191259803496435983985056153526892891420504298036353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G013082F01AtanPositive.lo) = N3.frac (1700665899504) 1099511627776 := root129_rdn_cert (1700665899504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1700665899506 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106752066381552486362983531606073321418132364354367355000112840166153030571515072221685498225785031525150110252600935492828006441759545313586647567184785936898041201645584383 rfl
  have hInt17 : (414668371191307007608210475631190656439912457184905312196835268414188698220032436543085010872368008989600486064235415678352014855666444344547112981319582602292072859142443159 : Int) * 1099511627776 ≤ (1700665899506 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 161338624405141532791096704564107049148410619216559651258568722880920327354027773823254322335706518945507509177446234322826886869348468377480958842385108463101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G013082F01AtanPositive.hi) = N3.frac (1700665899506) 1099511627776 := root129_rup_cert (1700665899506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082F01AtanValue.lo = N3.frac (106291618719) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G013082F01AtanValue.hi = N3.frac (850332949753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700665899504 : Int) * 68719476736 = (106291618719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082F01AtanPositive.lo) = q11EdgeS001G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700665899506 : Int) * 549755813888 = (850332949753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082F01AtanPositive.hi) = q11EdgeS001G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082F01 : EV := ⟨⟨((13374303605 : Rat) / 8589934592), ((1711910861445 : Rat) / 1099511627776)⟩, ⟨((2994637539025 : Rat) / 2199023255552), ((2994637539027 : Rat) / 2199023255552)⟩, ⟨((106291618719 : Rat) / 68719476736), ((850332949753 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G013082F01AtU_exact : edge q11EdgeS001G013082F01U q11EdgeS001G013082Y = q11EdgeS001G013082F01 := by
  refine q11Edge082_exact q11EdgeS001G013082F01U q11EdgeS001G013082Y q11EdgeS001G013082F01LogArgument q11EdgeS001G013082F01AtanArgument q11EdgeS001G013082F01LogValue q11EdgeS001G013082F01AtanValue q11EdgeS001G013082F01
    q11EdgeS001G013082F01LogArgument_exact q11EdgeS001G013082F01AtanArgument_exact q11EdgeS001G013082F01LogValue_exact q11EdgeS001G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F01U = N3.frac (305365260210742254109) (78256693740363205000) := rfl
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
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (305365260210742254109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305365260210742254109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082F01LogValue.lo = N3.frac (2994637539025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082F01LogValue.hi = N3.frac (2994637539027) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994637539025 : Int) * (2199023255552 : Int) = (2994637539025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) = N3.frac (2994637539025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994637539027 : Int) * (2199023255552 : Int) = (2994637539027 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) = N3.frac (2994637539027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082F01AtanValue.lo = N3.frac (106291618719) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G013082F01AtanValue.hi = N3.frac (850332949753) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994637539025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795614283473 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (795614283473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305365260210742254109 : Int) * (795614283473 : Int) * (172088289437669314886012764160000 : Int) = (242952962700115895480416925040557 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (242952962700115895480416925040557) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67221988061589576127348736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (106291618719 : Int) * (67221988061589576127348736 : Int) = (9759377065984492967109375 : Int) * 15651338748072641 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.lo) = N3.frac (9759377065984492967109375) (67221988061589576127348736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67221988061589576127348736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((242952962700115895480416925040557 : Int) * 67221988061589576127348736 + (9759377065984492967109375 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (267936967989036197476216925040557 : Int) * 172088289437669314886012764160000 * 67221988061589576127348736 := rfl
  have hBridge57 : ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.lo)) = N3.frac (267936967989036197476216925040557) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994637539027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795614283475 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (795614283475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305365260210742254109 : Int) * (795614283475 : Int) * (6883531577506772595440510566400 : Int) = (9718118508029065040033536381951 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (9718118508029065040033536381951) (6883531577506772595440510566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (850332949753 : Int) * (537775904492716609018789888 : Int) = (78075016527967760732265625 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.hi) = N3.frac (78075016527967760732265625) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((9718118508029065040033536381951 : Int) * 537775904492716609018789888 + (78075016527967760732265625 : Int) * 6883531577506772595440510566400) * (6883531577506772595440510566400 : Int) = (10717478719587052377406536381951 : Int) * 6883531577506772595440510566400 * 537775904492716609018789888 := rfl
  have hBridge77 : ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.hi)) = N3.frac (10717478719587052377406536381951) (6883531577506772595440510566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1711910861440 : Int) * 172088289437669314886012764160000 ≤ (267936967989036197476216925040557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14664776091927797843043897311232 rfl
  have hInt80 : (267936967989036197476216925040557 : Int) * 1099511627776 < ((1711910861440 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157423513345741517042968866848767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.lo))) = N3.frac (1711910861440) 1099511627776 := root129_rdn_cert (1711910861440 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6883531577506772595440510566400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1711910861445 : Int)-1) * 6883531577506772595440510566400 < (10717478719587052377406536381951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204886411255352240101314789375 rfl
  have hInt84 : (10717478719587052377406536381951 : Int) * 1099511627776 ≤ (1711910861445 : Int) * 6883531577506772595440510566400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5678645166251420355339195777024 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.hi))) = N3.frac (1711910861445) 1099511627776 := root129_rup_cert (1711910861445 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082F01.g.lo = N3.frac (13374303605) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1711910861440 : Int) * 8589934592 = (13374303605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.lo))) = q11EdgeS001G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082F01.g.hi = N3.frac (1711910861445) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1711910861445 : Int) * 1099511627776 = (1711910861445 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F01AtanValue.hi))) = q11EdgeS001G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082F01.l.lo = N3.frac (2994637539025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994637539025 : Int) * 2199023255552 = (2994637539025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.lo) = q11EdgeS001G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082F01.l.hi = N3.frac (2994637539027) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994637539027 : Int) * 2199023255552 = (2994637539027 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F01LogValue.hi) = q11EdgeS001G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082F01.a.lo = N3.frac (106291618719) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106291618719 : Int) * 68719476736 = (106291618719 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G013082F01AtanValue.lo = q11EdgeS001G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082F01.a.hi = N3.frac (850332949753) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850332949753 : Int) * 549755813888 = (850332949753 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G013082F01AtanValue.hi = q11EdgeS001G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082F01_exact : edge (q11EdgeS001G013082X + frequencyEdge 1) q11EdgeS001G013082Y = q11EdgeS001G013082F01 := by
  rw [q11EdgeS001G013082F01U_exact]
  exact q11EdgeS001G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
